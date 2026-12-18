{-# LANGUAGE DataKinds #-}

-- | Probability oracles for the double-dual arrow.
--
-- These checks exercise 'Circuit.Prob' and 'Circuit.Markov' (via the pipeline
-- executable) in isolation from the core wiring substrate.  They live here
-- because the core @circuits@ package no longer depends on probability
-- semantics.
module Main where

import Circuit.Axioma.Test (approx, runCheck, runCheckIO)
import Circuit.Category (K (..), id, (.))
import Circuit.Channel (Channel (..))
import Circuit.Poly (Mono, MooreP, monoIn)
import Circuit.Prob
  ( Prob,
    PureProb,
    discardP,
    embed,
    fromWeighted,
    kleisliToProb,
    mass,
    orP,
    parFG,
    parGF,
    probToKleisli,
    probToPure,
    pureToProb,
    runProbK,
    runPureProb,
    score,
    traceE,
    traceEN,
  )
import Control.Monad (replicateM_)
import Data.Functor.Identity (Identity)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.List (foldl', replicate)
import NumHask (MinPlus (..))
import NumHask.Algebra.Additive (Additive (..))
import NumHask.Algebra.Multiplicative (Multiplicative (..))
import Prelude hiding (id, (*), (+), (.))
import Prelude qualified as Pre

-- ---------------------------------------------------------------------------
-- Prob helpers for fragment oracles
-- ---------------------------------------------------------------------------

-- | Fair coin with total mass 1.
coin :: PureProb Double () Bool
coin = fromWeighted [(True, 0.25), (False, 0.75)]

-- | Unnormalised weighted measure with total mass 1.5.
unnorm :: PureProb Double () Bool
unnorm = fromWeighted [(True, 0.5), (False, 1.0)]

-- | A deliberately non-linear inhabitant: squares its continuation.
squareK :: PureProb Double a a
squareK = pureToProb $ \k p -> k p * k p

-- | Evaluate a measure-free morphism against a continuation on the output.
ev :: PureProb Double () b -> ((b -> Double) -> Double)
ev p k = runPureProb p (\((), b) -> k b) ((), ())

-- | Geometric trial body: state counts flips; heads escapes with the count.
geomBody :: Double -> PureProb Double (Either () Int) (Either Int Int)
geomBody p = pureToProb $ \k (x, e) ->
  let n = case e of Left () -> 0; Right m -> m
   in p * k (x, Left (n + 1)) + (1 - p) * k (x, Right (n + 1))

-- | A three-state walk on 'Int': from s, either exit with s (Left) or move to
-- s+1 (Right). Used for the Bool trace reachability oracle.
walkBody :: PureProb Bool (Either Int Int) (Either Int Int)
walkBody = orP (embed exit) (embed stepR)
  where
    exit e = Left (either id id e)
    stepR e = Right (either id id e + 1)

-- | Reachability test via the Bool least-fixpoint trace.
reach :: Int -> Bool
reach target = runPureProb (traceE walkBody) (\((), s) -> s == target) ((), 0)

-- ---------------------------------------------------------------------------
-- Keystone: MooreP (,) s (Prob Identity r) (Mono i o)
--
-- The stochastic Moore machine, stepped by expectation. The scalar @r@ selects
-- the semantics: @Double@ for probability, @MinPlus Double@ for min-plus /
-- Viterbi.
--
-- The runners seed a point mass at the caller's @s0@; the recurrent Channel
-- carries only commit and emit legs.
-- ---------------------------------------------------------------------------

-- | Run a finite-state stochastic Moore machine by expectation.
--
-- Given an enumeration of the state space, the machine, a list of inputs, a
-- query on the final emitted observation, and an initial state, return the
-- expected query value. The supplied state is emitted for an empty tape;
-- otherwise emit observes only the final post-commit state.
--
-- For @r = Double@ this is ordinary expectation over the final observation
-- distribution. For @r = MinPlus Double@ it is the min-plus cost of the cheapest
-- final observation.
expectSystem ::
  (Eq s, Additive r, Multiplicative r) =>
  [s] ->
  MooreP (,) s (Prob Identity r) (Mono i o) ->
  [i] ->
  (o -> r) ->
  s ->
  r
expectSystem states sys is q s0 =
  foldl' (+) zero [observe s * distFinal s | s <- states]
  where
    Channel commitLeg emitLeg = sys
    distFinal = foldl' step initDist is
    initDist s = if s == s0 then one else zero
    step dist i s' =
      foldl' (+) zero [dist s * pTrans s i s' | s <- states]
    pTrans s i s' =
      runPureProb
        commitLeg
        (\((), s'') -> if s' == s'' then one else zero)
        ((), (s, monoIn i))
    observe s =
      runPureProb
        emitLeg
        (\(_, (_, (o, ()))) -> q o)
        ((), s)

-- | Three-state chain for the keystone doctests.
data S3 = S0 | S1 | S2
  deriving (Eq, Show, Enum, Bounded)

-- | Probability semantics: a lazy random walk on three states.
--
-- From each state, stay with probability 0.5 and move to the next state
-- (cyclically) with probability 0.5.
chain3Prob :: MooreP (,) S3 (Prob Identity Double) (Mono () S3)
chain3Prob = Channel commitLeg emitLeg
  where
    commitLeg = pureToProb $ \k (x, (s, _)) ->
      let next = case s of
            S0 -> [(S0, 0.5), (S1, 0.5)]
            S1 -> [(S1, 0.5), (S2, 0.5)]
            S2 -> [(S2, 0.5), (S0, 0.5)]
       in foldl' (+) 0 [p * k (x, s') | (s', p) <- next]
    emitLeg = embed (\s -> ((), (s, ())))

-- | Min-plus semantics: the same graph with transition costs.
--
-- Staying costs 1, moving costs 2. The cheapest n-step path to a state is the
-- Viterbi value.
chain3MinPlus :: MooreP (,) S3 (Prob Identity (MinPlus Double)) (Mono () S3)
chain3MinPlus = Channel commitLeg emitLeg
  where
    commitLeg = pureToProb $ \k (x, (s, _)) ->
      let next = case s of
            S0 -> [(S0, MinPlus 1), (S1, MinPlus 2)]
            S1 -> [(S1, MinPlus 1), (S2, MinPlus 2)]
            S2 -> [(S2, MinPlus 1), (S0, MinPlus 2)]
       in foldl' (+) zero [c * k (x, s') | (s', c) <- next]
    emitLeg = embed (\s -> ((), (s, ())))

-- | Exact occupancy probabilities for the 3-state chain after @n@ steps,
-- starting from @S0@.
--
-- >>> occupancyProb 0
-- [1.0,0.0,0.0]
--
-- >>> occupancyProb 1
-- [0.5,0.5,0.0]
--
-- >>> occupancyProb 2
-- [0.25,0.5,0.25]
--
-- >>> occupancyProb 3
-- [0.25,0.375,0.375]
occupancyProb :: Int -> [Double]
occupancyProb n =
  [getMass s | s <- [S0, S1, S2]]
  where
    getMass s = expectSystem [S0, S1, S2] chain3Prob (replicate n ()) (\s' -> if s' == s then 1 else 0) S0

-- | Min-plus (Viterbi) cost to be in each state after @n@ steps, starting from
-- @S0@.
--
-- >>> viterbiCost 0
-- [0.0,Infinity,Infinity]
--
-- >>> viterbiCost 1
-- [1.0,2.0,Infinity]
--
-- >>> viterbiCost 2
-- [2.0,3.0,4.0]
viterbiCost :: Int -> [Double]
viterbiCost n =
  [getMinPlus (expectSystem [S0, S1, S2] chain3MinPlus (replicate n ()) (\s' -> if s' == s then one else zero) S0) | s <- [S0, S1, S2]]

-- | Cyclic successor on the three-state chain.
nextS :: S3 -> S3
nextS S0 = S1
nextS S1 = S2
nextS S2 = S0

-- | Discriminating machine: one commit advances the state, then emit advances
-- the observation again. From @S0@ with one input, the internal state is @S1@
-- while the emitted observation is @S2@. With no input, emit observes @S0@ as
-- @S1@. The same machine specialises to pure and effectful probability arrows.
shiftEmitSystem :: MooreP (,) S3 (Prob m r) (Mono () S3)
shiftEmitSystem = Channel commitLeg emitLeg
  where
    commitLeg = embed (\(s, _) -> nextS s)
    emitLeg = embed (\s -> ((), (nextS s, ())))

-- | Boolean semantics: from each state, staying and moving are both possible.
--
-- This is the reachability / model-checking row:
-- @expectSystem@ with @r = Bool@ answers "is there a path from @s0@ to an
-- emitted observation satisfying @q@ in exactly @n@ steps?"
chain3Bool :: MooreP (,) S3 (Prob Identity Bool) (Mono () S3)
chain3Bool = Channel commitLeg emitLeg
  where
    commitLeg = pureToProb $ \k (x, (s, _)) ->
      let next = case s of
            S0 -> [S0, S1]
            S1 -> [S1, S2]
            S2 -> [S2, S0]
       in foldl' (+) zero [k (x, s') | s' <- next]
    emitLeg = embed (\s -> ((), (s, ())))

-- | States reachable from @S0@ in exactly @n@ steps under the Boolean
-- transition relation.
--
-- >>> reachable 0
-- [S0]
--
-- >>> reachable 1
-- [S0,S1]
--
-- >>> reachable 2
-- [S0,S1,S2]
reachable :: Int -> [S3]
reachable n = filter (\s -> expectSystem [S0, S1, S2] chain3Bool (replicate n ()) (== s) S0) [S0, S1, S2]

-- ---------------------------------------------------------------------------
-- Keystone row: K IO (Monte Carlo rollout)
--
-- The scalar axis lists @Log Double@ for this row; the executable uses plain
-- @Double@ for normalized sampling.  The @Log Double@ variant is the same
-- structure accumulating log importance weights.
-- ---------------------------------------------------------------------------

-- | Tiny deterministic RNG so the Monte Carlo axioms are reproducible without
-- adding a dependency.
newtype RNG = RNG {rngState :: Int}

-- | Linear congruential generator step, returning a value in @[0,1)@.
stepRNG :: RNG -> (Double, RNG)
stepRNG (RNG s) =
  let modulus = 2 ^ (31 :: Int) :: Int
      s' = (1103515245 * s + 12345) `Pre.rem` modulus
   in (fromIntegral s' / fromIntegral modulus, RNG s')

sampleDouble :: IORef RNG -> IO Double
sampleDouble ref = do
  rng <- readIORef ref
  let (u, rng') = stepRNG rng
  writeIORef ref rng'
  pure u

-- | Monte Carlo version of the three-state chain: sample a successor rather
-- than enumerating the expectation.
chain3IO :: IORef RNG -> MooreP (,) S3 (Prob IO Double) (Mono () S3)
chain3IO ref = Channel commitLeg emitLeg
  where
    commitLeg = kleisliToProb $ \k -> K $ \(x, (s, _)) -> do
      u <- sampleDouble ref
      let s' = if u < 0.5 then s else nextS s
      runK k (x, s')
    emitLeg = embed (\s -> ((), (s, ())))

-- | Effectful form of 'shiftEmitSystem'. The emission count distinguishes a
-- final-only observation from a runner that emits and discards at every step.
countingShiftEmitIO :: IORef Int -> MooreP (,) S3 (Prob IO Double) (Mono () S3)
countingShiftEmitIO emissions = Channel commitLeg emitLeg
  where
    commitLeg = embed (\(s, _) -> nextS s)
    emitLeg = kleisliToProb $ \k -> K $ \(x, s) -> do
      modifyIORef' emissions (+ 1)
      runK k (x, ((), (nextS s, ())))

-- | Run one @K IO@ trajectory for @n@ steps, returning the final emitted
-- observation. Commit-produced states feed later commits in tape order; emit
-- observes only the final state, or the supplied state when @n = 0@.
--
-- The continuations passed to 'runProbK' return a dummy scalar and write the
-- sampled state or observation into a fresh 'IORef'; this is how we extract
-- values from an expectation transformer. This tape fold is distinct from a
-- one-step client that composes commit and emit directly.
runTrajectoryIO :: MooreP (,) s (Prob IO Double) (Mono () o) -> Int -> s -> IO o
runTrajectoryIO sys n s0 = go n s0 >>= observe
  where
    Channel commitLeg emitLeg = sys
    go 0 s = pure s
    go m s = step s >>= go (m - 1)
    step s = do
      nextRef <- newIORef s
      let cont = K $ \(_, s') -> writeIORef nextRef s' >> pure 0
      _ <- runK (runProbK commitLeg cont) ((), (s, monoIn ()))
      readIORef nextRef
    observe s = do
      outputRef <- newIORef Nothing
      let cont = K $ \(_, (_, (o, ()))) -> writeIORef outputRef (Just o) >> pure 0
      _ <- runK (runProbK emitLeg cont) ((), s)
      readIORef outputRef >>= \case
        Just o -> pure o
        Nothing -> error "runTrajectoryIO: emitLeg produced no observation"

-- | Empirical occupancy probabilities after @nSteps@, estimated from
-- @nTrials@ trajectories starting at @s0@.
mcOccupancy :: MooreP (,) S3 (Prob IO Double) (Mono () S3) -> Int -> Int -> S3 -> IO [Double]
mcOccupancy sys nTrials nSteps s0 = do
  counts <- newIORef (0 :: Int, 0, 0)
  let trial = do
        s <- runTrajectoryIO sys nSteps s0
        modifyIORef' counts $ \(c0, c1, c2) -> case s of
          S0 -> (c0 + 1, c1, c2)
          S1 -> (c0, c1 + 1, c2)
          S2 -> (c0, c1, c2 + 1)
  replicateM_ nTrials trial
  (c0, c1, c2) <- readIORef counts
  let total = fromIntegral nTrials :: Double
  let toDouble :: Int -> Double
      toDouble = fromIntegral
  pure [toDouble c0 / total, toDouble c1 / total, toDouble c2 / total]

-- | The pure old/new maps preserve continuation calls at a non-unit channel.
pureNonUnitRoundTrip :: Bool
pureNonUnitRoundTrip =
  let p =
        pureToProb
          ( \cont (ch, n) ->
              fromIntegral n * cont (ch, True) + cont (ch, False)
          ) ::
          PureProb Double Int Bool
      test (ch, b) = (if ch then 2 else 3) * if b then 5 else 7
      expected = 3 * test (False, True) + test (False, False)
      extracted = probToPure p test (False, 3)
      reembedded = runPureProb (pureToProb (probToPure p)) test (False, 3)
   in extracted == expected && reembedded == expected

-- | The Kleisli old/new maps preserve effects and results at a non-unit channel.
kleisliNonUnitRoundTrip :: IO Bool
kleisliNonUnitRoundTrip = do
  visits <- newIORef ([] :: [Int])
  let p =
        kleisliToProb
          ( \k -> K $ \(ch, n) -> do
              modifyIORef' visits (<> [n])
              runK k (ch, odd n)
          ) ::
          Prob IO (Bool, Bool) Int Bool
      cont = K $ \(ch, b) -> pure (ch, b)
      run p' = runK (runProbK p' cont) (False, 3)
  direct <- run p
  roundTripped <- run (kleisliToProb (probToKleisli p))
  seen <- readIORef visits
  pure (direct == (False, True) && roundTripped == direct && seen == [3, 3])

main :: IO ()
main = do
  results <-
    sequence
      [ -- Exact representation maps at non-unit channels
        runCheck "Prob pure old/new maps roundtrip at a non-unit channel" pureNonUnitRoundTrip,
        -- Deterministic fragment
        runCheck "Prob embed preserves identity" $
          let k ((), b) = fromIntegral b :: Double
           in runPureProb (embed id) k ((), 5 :: Int) == k ((), 5 :: Int),
        runCheck "Prob embed preserves composition" $
          let f = (+ 10) :: Int -> Int
              g = (* 3) :: Int -> Int
              k ((), c) = fromIntegral c :: Double
           in runPureProb (embed (f Pre.. g)) k ((), 5)
                == runPureProb (embed f . embed g) k ((), 5),
        -- Score modality structure
        runCheck "Prob score anti-homomorphism" $
          let w = (* 2.0) :: Double -> Double
              v = (+ 3.0) :: Double -> Double
              k ((), _) = 1.0 :: Double
           in runPureProb (score w . score v) k ((), 5 :: Int)
                == runPureProb (score (v Pre.. w)) k ((), 5 :: Int),
        runCheck "Prob score endos need not commute" $
          let w = (* 2.0) :: Double -> Double
              v = (+ 3.0) :: Double -> Double
              k ((), _) = 1.0 :: Double
           in runPureProb (score w . score v) k ((), 5 :: Int)
                /= runPureProb (score v . score w) k ((), 5 :: Int),
        -- Linear fragment: multiplicative endos central against real measures
        runCheck "Prob centrality of (*2) vs coin (linear fragment)" $
          approx
            (ev (score (* 2) . coin) (\b -> if b then 10 else 1))
            (ev (coin . score (* 2)) (\b -> if b then 10 else 1)),
        -- Affine/Markov fragment: affine endos central exactly on mass-1
        runCheck "Prob centrality of (+3) vs coin (mass 1, affine fragment)" $
          approx
            (ev (score (+ 3) . coin) (\b -> if b then 10 else 1))
            (ev (coin . score (+ 3)) (\b -> if b then 10 else 1)),
        runCheck "Prob centrality of (+3) fails off mass-1 fragment" $
          not
            ( approx
                (ev (score (+ 3) . unnorm) (\b -> if b then 10 else 1))
                (ev (unnorm . score (+ 3)) (\b -> if b then 10 else 1))
            ),
        -- Outside the linear fragment even normalised measures fail centrality
        runCheck "Prob centrality of (^2) fails vs coin" $
          not
            ( approx
                (ev (score (^ (2 :: Int)) . coin) (\b -> if b then 10 else 1))
                (ev (coin . score (^ (2 :: Int))) (\b -> if b then 10 else 1))
            ),
        -- Fubini on the linear fragment
        runCheck "Prob parFG == parGF on coin x coin (Fubini)" $
          let k ((), (b, d)) = (if b then 10 else 1) * (if d then 100 else 1) :: Double
           in approx
                (runPureProb (parFG coin coin) k ((), ((), ())))
                (runPureProb (parGF coin coin) k ((), ((), ()))),
        runCheck "Prob parFG != parGF with squareK x coin (premonoidal)" $
          let k ((), (b, d)) = b + (if d then 10 else 1) :: Double
           in not
                ( approx
                    (runPureProb (parFG squareK coin) k ((), (2.0, ())))
                    (runPureProb (parGF squareK coin) k ((), (2.0, ())))
                ),
        -- Mass detects affineness / discardability
        runCheck "Prob mass detects score breaking affineness" $
          approx (mass (score (* 2) . coin) ()) 2.0
            && approx (mass coin ()) 1.0,
        -- Traced Either: computability graded by scalar
        runCheck "Prob traceEN converges to 1/p for geometric (error ~ q^fuel)" $
          let e n = ev (traceEN 0 n (geomBody 0.5)) fromIntegral
           in approx (e 60) 2.0 && e 5 < e 20 && e 20 < e 60,
        runCheck "Prob Bool trace reachability via lazy (||)" $
          reach 2,
        -- Keystone: MooreP (,) (Prob Identity r) s (Mono i o)
        runCheck "Keystone: pure probability Channel observes the supplied zero-step seed" $
          occupancyProb 0 == [1.0, 0.0, 0.0],
        runCheck "Keystone: exact occupancy after 2 steps" $
          occupancyProb 2 == [0.25, 0.5, 0.25],
        runCheck "Keystone: exact occupancy after 3 steps" $
          let probs = occupancyProb 3
              (p0, p1, p2) = case probs of
                [p0', p1', p2'] -> (p0', p1', p2')
                _ -> error "unreachable" -- occupancyProb 3 returns exactly three probabilities
           in approx p0 0.25 && approx p1 0.375 && approx p2 0.375,
        runCheck "Keystone: min-plus Channel observes the supplied zero-step seed" $
          viterbiCost 0 == [0.0, 1 / 0, 1 / 0],
        runCheck "Keystone: min-plus Viterbi cost after 2 steps" $
          viterbiCost 2 == [2.0, 3.0, 4.0],
        runCheck "Keystone: min-plus Viterbi cost after 3 steps" $
          viterbiCost 3 == [3.0, 4.0, 5.0],
        -- Bool reachability row
        runCheck "Keystone: Bool Channel observes the supplied zero-step seed" $
          reachable 0 == [S0],
        runCheck "Keystone: reachability after 1 step" $
          reachable 1 == [S0, S1],
        runCheck "Keystone: reachability after 2 steps" $
          reachable 2 == [S0, S1, S2],
        -- Emit-observing fold: S0 commits to S1, then emits S2
        runCheck "Keystone: pure runner observes emit (positive witness)" $
          expectSystem [S0, S1, S2] shiftEmitSystem [()] (== S2) S0,
        runCheck "Keystone: pure runner rejects the bypassed state (negative witness)" $
          not (expectSystem [S0, S1, S2] shiftEmitSystem [()] (== S1) S0),
        runCheck "Keystone: pure empty tape emits the supplied state" $
          expectSystem [S0, S1, S2] shiftEmitSystem [] (== S1) S0,
        -- K IO Monte Carlo row
        runCheckIO "Prob Kleisli old/new maps roundtrip at a non-unit channel" kleisliNonUnitRoundTrip,
        runCheckIO "Keystone: K IO Channel returns the supplied zero-step seed" $ do
          ref <- newIORef (RNG 0)
          runTrajectoryIO (chain3IO ref) 0 S0 >>= pure . (== S0),
        runCheckIO "Keystone: sampled runner observes emit once (positive witness)" $ do
          emissions <- newIORef 0
          observed <- runTrajectoryIO (countingShiftEmitIO emissions) 2 S0
          count <- readIORef emissions
          pure $ observed == S0 && count == 1,
        runCheckIO "Keystone: sampled runner rejects the bypassed state (negative witness)" $ do
          emissions <- newIORef 0
          observed <- runTrajectoryIO (countingShiftEmitIO emissions) 2 S0
          count <- readIORef emissions
          pure $ observed /= S2 && count == 1,
        runCheckIO "Keystone: sampled empty tape emits the supplied state" $ do
          emissions <- newIORef 0
          observed <- runTrajectoryIO (countingShiftEmitIO emissions) 0 S0
          count <- readIORef emissions
          pure $ observed == S1 && count == 1,
        runCheckIO "Keystone: deterministic trajectory prefixes and RNG are preserved" $ do
          outcomes <-
            mapM
              (\n -> newIORef (RNG 0) >>= \ref -> runTrajectoryIO (chain3IO ref) n S0)
              [0 .. 8]
          ref <- newIORef (RNG 0)
          _ <- runTrajectoryIO (chain3IO ref) 8 S0
          finalRNG <- readIORef ref
          pure $ outcomes == [S0, S0, S1, S1, S2, S2, S0, S0, S1] && rngState finalRNG == 1293799192,
        runCheckIO "Keystone: Monte Carlo occupancy after 2 steps" $ do
          ref <- newIORef (RNG 0)
          [p0, p1, p2] <- mcOccupancy (chain3IO ref) 10000 2 S0
          pure $ abs (p0 - 0.25) < 0.02 && abs (p1 - 0.5) < 0.02 && abs (p2 - 0.25) < 0.02
      ]
  if and results
    then putStrLn "\nAll tests passed."
    else error "Some tests failed."

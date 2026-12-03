{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-redundant-constraints #-}

-- | Probability as a quantified channel-preserving 'Step' over CPS.
--
-- A morphism @Prob m r a b@ is an expectation transformer. Its quantified
-- channel @ch@ is the residual used by strength and parallel composition; its
-- fixed scalar @r@ remains the result type of the local continuation monad
-- 'CPS'. Pure transformers use @m = Identity@ and effectful transformers use
-- their sampling or inference monad directly.
--
-- The representation is extensionally equivalent to the former double-dual
-- surface at every channel. 'pureToProb' / 'probToPure' and 'kleisliToProb' /
-- 'probToKleisli' are the explicit old/new maps. No naturality assumption is
-- needed for those round trips.
--
-- The tensor action on @Prob@ is /premonoidal/ in general: 'parFG' and 'parGF'
-- are distinct nestings and agree only on the linear (commutative) fragment.
-- There is deliberately no canonical 'Circuit.Tensor.Tensor' instance.
module Circuit.Prob
  ( -- * Local continuation monad
    CPS (..),
    liftCPS,

    -- * Quantified-Step probability arrow
    Prob (..),
    PureProb,
    PureTransformer,
    KleisliTransformer,

    -- * Exact old/new representation maps
    pureToProb,
    probToPure,
    kleisliToProb,
    probToKleisli,

    -- * Eliminators
    probCPS,
    runProb,
    runPureProb,
    runProbK,

    -- * Primitive constructors
    embed,
    fromKernel,
    fromWeighted,
    score,
    mass,
    massK,

    -- * Cartesian copy/discard (deterministic)
    copyP,
    discardP,

    -- * Choice combined by a scalar operation
    choiceBy,
    orP,

    -- * Parallel nestings (Fubini on the linear fragment)
    parFG,
    parGF,

    -- * Traced Either (explicit, computability varies by scalar)
    traceE,
    traceEN,

    -- * Semiring scalars
    Semiring (..),
    Tropical (..),
  )
where

import Circuit.Category (Category (..), K (..))
import Circuit.Channel (Step (..))
import Circuit.Tensor (Unit, Unital (..))
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Functor.Identity (Identity (..))
import Prelude hiding (id, (.))
import Prelude qualified

-- $setup
-- >>> import Circuit.Prob
-- >>> import Prelude hiding (id, (.))

-- | A semiring: an additive monoid and a multiplicative monoid, with
-- multiplication distributing over addition.
--
-- This class is intentionally minimal. It captures the scalar structure
-- needed by 'Circuit.Prob' without pulling in a full numeric prelude.
class Semiring r where
  sAdd :: r -> r -> r
  sMul :: r -> r -> r
  sZero :: r
  sOne :: r

-- | Min-plus tropical semiring over 'Double'.
--
-- Addition is 'min', multiplication is ordinary addition, the additive unit
-- is positive infinity, and the multiplicative unit is zero.
newtype Tropical = Tropical {getTropical :: Double}
  deriving (Eq, Ord, Show)

instance Semiring Tropical where
  sAdd (Tropical a) (Tropical b) = Tropical (Prelude.min a b)
  sMul (Tropical a) (Tropical b) = Tropical (a + b)
  sZero = Tropical (1 / 0)
  sOne = Tropical 0

-- | 'Double' is the usual probability semiring.
instance Semiring Double where
  sAdd = (+)
  sMul = (*)
  sZero = 0
  sOne = 1

-- | 'Bool' is the reachability / model-checking semiring.
instance Semiring Bool where
  sAdd = (||)
  sMul = (&&)
  sZero = False
  sOne = True

-- | The continuation monad with fixed scalar @r@ over @m@.
--
-- This is the local equivalent of @ContT r m@. Its instances need no
-- structure on @m@; 'liftCPS' is where the underlying monad is required.
newtype CPS m r a = CPS
  { runCPS :: (a -> m r) -> m r
  }

instance Functor (CPS m r) where
  fmap f (CPS c) = CPS $ \k -> c (k . f)

instance Applicative (CPS m r) where
  pure a = CPS ($ a)
  CPS cf <*> CPS ca = CPS $ \k -> cf (\f -> ca (k . f))

instance Monad (CPS m r) where
  CPS c >>= f = CPS $ \k -> c (\a -> runCPS (f a) k)

-- | Lift an underlying effect into 'CPS'.
liftCPS :: (Monad m) => m a -> CPS m r a
liftCPS ma = CPS $ \k -> ma >>= k

-- | A probability morphism is one channel-preserving 'Step' at every residual
-- channel @ch@, over Kleisli arrows into 'CPS'.
--
-- At each @ch@, uncurrying gives the former representation:
--
-- > (ch,a) -> (((ch,b) -> m r) -> m r)
-- >   ≅ (((ch,b) -> m r) -> (ch,a) -> m r)
--
-- Thus @ch@ is not machine state and @r@ is not dropped by the encoding.
newtype Prob m r a b = Prob
  { probStep :: forall ch. Step (,) (,) ch ch (K (CPS m r)) a b
  }

-- | Pure probability morphisms.
type PureProb r a b = Prob Identity r a b

-- | The former pure double-dual surface.
type PureTransformer r a b = forall ch. ((ch, b) -> r) -> (ch, a) -> r

-- | The former effectful double-dual surface.
type KleisliTransformer m r a b = forall ch. K m (ch, b) r -> K m (ch, a) r

-- | Embed a former pure transformer. The channel is preserved literally.
pureToProb :: PureTransformer r a b -> PureProb r a b
pureToProb f = probCPS $ \(ch, a) -> CPS $ \k ->
  Identity (f (runIdentity . k) (ch, a))
{-# INLINE pureToProb #-}

-- | Extract a pure transformer at every channel.
probToPure :: PureProb r a b -> PureTransformer r a b
probToPure p k (ch, a) = runIdentity (runProb p (Identity . k) (ch, a))
{-# INLINE probToPure #-}

-- | Embed a former Kleisli transformer. The channel is preserved literally.
kleisliToProb :: KleisliTransformer m r a b -> Prob m r a b
kleisliToProb f = probCPS $ \ca -> CPS $ \k -> runK (f (K k)) ca
{-# INLINE kleisliToProb #-}

-- | Extract a Kleisli transformer at every channel.
probToKleisli :: Prob m r a b -> KleisliTransformer m r a b
probToKleisli p (K k) = K (runProb p k)
{-# INLINE probToKleisli #-}

-- | Construct a probability morphism directly from its quantified CPS step.
probCPS :: (forall ch. (ch, a) -> CPS m r (ch, b)) -> Prob m r a b
probCPS f = Prob (Step (K f))
{-# INLINE probCPS #-}

-- | Apply a probability morphism to a raw continuation at any channel.
runProb :: Prob m r a b -> ((ch, b) -> m r) -> (ch, a) -> m r
runProb p k ca = runCPS (runK (step (probStep p)) ca) k
{-# INLINE runProb #-}

-- | Apply a pure probability morphism to a plain continuation.
runPureProb :: PureProb r a b -> ((ch, b) -> r) -> (ch, a) -> r
runPureProb p k ca = runIdentity (runProb p (Identity . k) ca)
{-# INLINE runPureProb #-}

-- | Apply an effectful probability morphism to a Kleisli continuation.
runProbK :: Prob m r a b -> K m (ch, b) r -> K m (ch, a) r
runProbK p (K k) = K (runProb p k)
{-# INLINE runProbK #-}

-- | Run the quantified step at one channel.
runStepCPS :: Prob m r a b -> (ch, a) -> CPS m r (ch, b)
runStepCPS p = runK (step (probStep p))
{-# INLINE runStepCPS #-}

-- | Identity and composition are Step composition in the CPS-lifted base.
instance Category (Prob m r) where
  id = Prob (Step id)
  {-# INLINE id #-}

  Prob f . Prob g = Prob (f . g)
  {-# INLINE (.) #-}

-- | Embed a deterministic function.
--
-- >>> runPureProb (embed (+1)) snd (False, 41 :: Int)
-- 42
embed :: (a -> b) -> Prob m r a b
embed h = probCPS $ \(ch, a) -> pure (ch, h a)
{-# INLINE embed #-}

-- | Build a finite weighted kernel. Continuations are evaluated left to right
-- in @m@ and their weighted results are combined with the scalar operations.
fromKernel :: (Monad m, Semiring r) => (a -> [(b, r)]) -> Prob m r a b
fromKernel f = probCPS $ \(ch, a) -> CPS $ \k -> do
  rs <- traverse (\(b, w) -> fmap (sMul w) (k (ch, b))) (f a)
  pure (foldr sAdd sZero rs)
{-# INLINE fromKernel #-}

-- | Build a probability morphism from a finite weighted table.
fromWeighted :: (Monad m, Semiring r) => [(b, r)] -> Prob m r () b
fromWeighted = fromKernel . const
{-# INLINE fromWeighted #-}

-- | Scale the result of a continuation.
--
-- The anti-homomorphism @score w . score v = score (v . w)@ is preserved.
score :: (Functor m) => (r -> r) -> Prob m r a a
score scale = probCPS $ \(ch, a) -> CPS $ \k -> fmap scale (k (ch, a))
{-# INLINE score #-}

-- | Compute total pure mass against the unit continuation.
--
-- >>> let coin = fromWeighted [(True, 0.25), (False, 0.75)] :: PureProb Double () Bool
-- >>> mass coin ()
-- 1.0
mass :: (Semiring r) => PureProb r a b -> a -> r
mass p a = runPureProb p (const sOne) ((), a)
{-# INLINE mass #-}

-- | Compute total effectful mass against a supplied unit continuation.
massK :: (Monad m) => r -> Prob m r a b -> a -> m r
massK one p a = runProb p (const (pure one)) ((), a)
{-# INLINE massK #-}

-- | Deterministic copy.
copyP :: Prob m r a (a, a)
copyP = embed (\a -> (a, a))
{-# INLINE copyP #-}

-- | Deterministic discard.
discardP :: Prob m r a ()
discardP = embed (const ())
{-# INLINE discardP #-}

-- | Binary choice combined by a scalar operation. Effectful choices evaluate
-- the left computation and then the right computation.
choiceBy :: (Monad m) => (r -> r -> r) -> Prob m r a b -> Prob m r a b -> Prob m r a b
choiceBy combine p q = probCPS $ \ca -> CPS $ \k -> do
  x <- runCPS (runStepCPS p ca) k
  y <- runCPS (runStepCPS q ca) k
  pure (combine x y)
{-# INLINE choiceBy #-}

-- | Angelic choice for @r = Bool@.
orP :: (Monad m) => Prob m Bool a b -> Prob m Bool a b -> Prob m Bool a b
orP = choiceBy (||)
{-# INLINE orP #-}

-- | Deterministic cartesian structural morphisms.
instance Assoc (,) (Prob m r) where
  assoc = embed assoc
  {-# INLINE assoc #-}
  assoc' = embed assoc'
  {-# INLINE assoc' #-}

instance OuterSwap (,) (Prob m r) where
  outerSwap = embed outerSwap
  {-# INLINE outerSwap #-}

-- | Cartesian strength instantiates the residual channel at @(ch,s)@.
instance Strength (,) (Prob m r) where
  strength p = probCPS $ \(ch, (s, a)) -> CPS $ \k ->
    runProb p (\((ch', s'), b) -> k (ch', (s', b))) ((ch, s), a)
  {-# INLINE strength #-}

-- | Deterministic unitors remain available despite the refusal of a canonical
-- premonoidal tensor.
instance Unital (,) (Prob m r) where
  unitl = embed unitl
  {-# INLINE unitl #-}
  unitl' = embed unitl'
  {-# INLINE unitl' #-}
  unitr = embed unitr
  {-# INLINE unitr #-}
  unitr' = embed unitr'
  {-# INLINE unitr' #-}

-- | Deterministic cocartesian structural morphisms.
instance Assoc Either (Prob m r) where
  assoc = embed assoc
  {-# INLINE assoc #-}
  assoc' = embed assoc'
  {-# INLINE assoc' #-}

instance OuterSwap Either (Prob m r) where
  outerSwap = embed outerSwap
  {-# INLINE outerSwap #-}

-- | Either strength leaves the residual alternative untouched and transforms
-- the payload alternative.
instance Strength Either (Prob m r) where
  strength p = probCPS $ \(ch, e) -> CPS $ \k -> case e of
    Left a -> k (ch, Left a)
    Right b -> runProb p (\(ch', c) -> k (ch', Right c)) (ch, b)
  {-# INLINE strength #-}

instance Unital Either (Prob m r) where
  unitl = embed unitl
  {-# INLINE unitl #-}
  unitl' = embed unitl'
  {-# INLINE unitl' #-}
  unitr = embed unitr
  {-# INLINE unitr #-}
  unitr' = embed unitr'
  {-# INLINE unitr' #-}

-- | Parallel composition with @f@ then @g@ in operational order. The extended
-- channels preserve the former nesting exactly, including non-unit contexts.
parFG :: Prob m r a b -> Prob m r c d -> Prob m r (a, c) (b, d)
parFG f g = probCPS $ \(ctx, (a, c)) -> CPS $ \k ->
  runProb
    f
    ( \((ctx', c'), b) ->
        runProb
          g
          (\((ctx'', b'), d) -> k (ctx'', (b', d)))
          ((ctx', b), c')
    )
    ((ctx, c), a)
{-# INLINE parFG #-}

-- | The other premonoidal nesting, with @g@ then @f@ in operational order.
parGF :: Prob m r a b -> Prob m r c d -> Prob m r (a, c) (b, d)
parGF f g = probCPS $ \(ctx, (a, c)) -> CPS $ \k ->
  runProb
    g
    ( \((ctx', a'), d) ->
        runProb
          f
          (\((ctx'', d'), b) -> k (ctx'', (b, d')))
          ((ctx', d), a')
    )
    ((ctx, a), c)
{-# INLINE parGF #-}

-- | Least-fixpoint trace over 'Either'. @Right@ values feed back and @Left@
-- values escape. Strict numeric scalars can diverge on genuine cycles;
-- 'traceEN' supplies the explicit bounded alternative.
traceE :: Prob m r (Either a s) (Either b s) -> Prob m r a b
traceE p = probCPS $ \(x, a) -> CPS $ \k ->
  let step' (x', Left b) = k (x', b)
      step' (x', Right s) = runProb p step' (x', Right s)
   in runProb p step' (x, Left a)
{-# INLINE traceE #-}

-- | Fuel-bounded 'traceE'. Exhausted re-entries contribute @zero@.
traceEN :: (Applicative m) => r -> Int -> Prob m r (Either a s) (Either b s) -> Prob m r a b
traceEN zero n0 p = probCPS $ \(x, a) -> CPS $ \k ->
  let step' _ (x', Left b) = k (x', b)
      step' n (x', Right s)
        | n <= 0 = pure zero
        | otherwise = runProb p (step' (n - 1)) (x', Right s)
   in runProb p (step' n0) (x, Left a)
{-# INLINE traceEN #-}

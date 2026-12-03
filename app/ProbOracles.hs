{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Prob separator oracles for the @circuits-axioma-pipeline@ executable.
module ProbOracles
  ( probEqOver,
    probEqDoubleOver,
    probCopySep,
    probCopySepDouble,
    probDiscardSep,
  )
where

import Circuit.Axioma.Test (approx, pairBoolFns, pairDoubleFns)
import Circuit.Prob (PureProb, probToPure)
import Prelude hiding (curry, id, uncurry, (.))

-- | Equality oracle for @PureProb r a b@ using a supplied input set and
-- continuation set.
probEqOver ::
  forall a b r.
  (Bounded a, Enum a, Eq r) =>
  [b -> r] ->
  PureProb r a b ->
  PureProb r a b ->
  Bool
probEqOver ks p q =
  and
    [ probToPure p (\((), b) -> k b) ((), a) == probToPure q (\((), b) -> k b) ((), a)
    | k <- ks,
      a <- [minBound .. maxBound :: a]
    ]

-- | Equality oracle for @PureProb Double a b@ using a supplied input set and
-- {0,1}-valued continuation set.
probEqDoubleOver ::
  forall a b.
  (Bounded a, Enum a) =>
  [b -> Double] ->
  PureProb Double a b ->
  PureProb Double a b ->
  Bool
probEqDoubleOver ks p q =
  and
    [ approx (probToPure p (\((), b) -> k b) ((), a)) (probToPure q (\((), b) -> k b) ((), a))
    | k <- ks,
      a <- [minBound .. maxBound :: a]
    ]

-- | Separator predicate for copy-naturality with a 'Bool' scalar.
probCopySep ::
  forall a b.
  (Bounded a, Enum a, Bounded b, Enum b, Eq b) =>
  PureProb Bool a (b, b) ->
  PureProb Bool a (b, b) ->
  Bool
probCopySep =
  probEqOver (pairBoolFns bs)
  where
    bs = [minBound .. maxBound :: b]

-- | Separator predicate for copy-naturality with a 'Double' scalar.
probCopySepDouble ::
  forall a b.
  (Bounded a, Enum a, Bounded b, Enum b, Eq b) =>
  PureProb Double a (b, b) ->
  PureProb Double a (b, b) ->
  Bool
probCopySepDouble =
  probEqDoubleOver (map toDoubleFn (pairBoolFns bs))
  where
    bs = [minBound .. maxBound :: b]
    toDoubleFn k (b1, b2) = if k (b1, b2) then 1 else 0 :: Double

-- | Separator predicate for discard-naturality with a 'Double' scalar.
probDiscardSep ::
  forall a.
  (Bounded a, Enum a) =>
  PureProb Double a () ->
  PureProb Double a () ->
  Bool
probDiscardSep =
  probEqDoubleOver [const 0, const 1]

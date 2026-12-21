-- | Local oracle helpers for the circuits-prob Axioma executables.
--
-- Finite enumeration, approximate floating-point equality, and verdict-row
-- printing moved here from Circuit.Axioma.Test; names and the corrected
-- empty-domain contract are preserved.
module Support
  ( approx,
    enumFunctions,
    enumCartesian,
    allBoolFns,
    pairBoolFns,
    pairDoubleFns,
    runCheck,
    runCheckIO,
  )
where

import Control.Monad (replicateM)
import Data.Maybe (fromMaybe)

-- | Approximate equality for floating-point oracles.
approx :: Double -> Double -> Bool
approx x y = abs (x - y) < 1e-9

-- | Print one named check's verdict and return it.
runCheck :: String -> Bool -> IO Bool
runCheck label ok = do
  putStrLn ((if ok then "PASS " else "FAIL ") <> label)
  pure ok

-- | Run an effectful check, print its verdict, and return it.
runCheckIO :: String -> IO Bool -> IO Bool
runCheckIO label action = action >>= runCheck label

-- | Enumerate all functions from a finite domain to a finite codomain.
--
-- The domain list is the exhaustive finite enumeration of the domain, so the
-- result has cardinality @|codomain| ^ |domain|@ — including @n^0 = 1@ and
-- @0^0 = 1@. An empty domain returns a singleton function (an empty case over
-- the uninhabited argument, since no listed input exists) for every codomain,
-- including @[]@. A nonempty domain with an empty codomain returns @[]@.
enumFunctions :: (Eq a) => [a] -> [b] -> [a -> b]
enumFunctions [] _ = [emptyFunction]
enumFunctions _ [] = []
enumFunctions domain codomain@(defaultVal : _) =
  map
    (\vals x -> fromMaybe defaultVal (lookup x (zip domain vals)))
    (replicateM (length domain) codomain)

-- | The unique function from an empty type, by empty case.
emptyFunction :: a -> b
emptyFunction x = case x of {}

-- | Cartesian product of two lists.
enumCartesian :: [a] -> [b] -> [(a, b)]
enumCartesian xs ys = [(x, y) | x <- xs, y <- ys]

-- | All functions from a finite bounded enumerable type to 'Bool'.
allBoolFns :: forall a. (Bounded a, Enum a) => [a -> Bool]
allBoolFns =
  map (\bits a -> bits !! offset a) (replicateM width [False, True])
  where
    lo, hi :: Integer
    lo = toInteger (fromEnum (minBound :: a))
    hi = toInteger (fromEnum (maxBound :: a))
    widthInteger :: Integer
    widthInteger = hi - lo + 1
    width :: Int
    width
      | widthInteger <= 0 =
          error "allBoolFns: invalid Bounded Enum range (minBound > maxBound)"
      | widthInteger > toInteger (maxBound :: Int) =
          error "allBoolFns: Bounded Enum range too wide for list indexing"
      | otherwise = fromInteger widthInteger
    offset :: a -> Int
    offset x =
      let i = toInteger (fromEnum x) - lo
       in if i < 0 || i >= widthInteger
            then error "allBoolFns: enumeration value outside minBound..maxBound"
            else fromInteger i

-- | All functions on pairs drawn from the supplied finite enumeration.
pairBoolFns :: forall b. (Eq b) => [b] -> [(b, b) -> Bool]
pairBoolFns bs = enumFunctions (enumCartesian bs bs) [False, True]

-- | Boolean-valued pair functions rendered as {0,1}-valued 'Double' functions.
pairDoubleFns :: (Eq b) => [b] -> [(b, b) -> Double]
pairDoubleFns bs = map (\k p -> if k p then 1 else 0) (pairBoolFns bs)

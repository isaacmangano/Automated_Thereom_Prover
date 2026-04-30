module Metrics where

mean :: Fractional a => [a] -> a
mean [] = 0
mean xs = total / fromIntegral count where 
    total = sum xs 
    count = length xs

sampleVariance :: Floating a => [a] -> a
sampleVariance [] = 0
sampleVariance xs = sqDiffs / (n - 1) where
    m = mean xs
    sqDiffsList = map (\x -> (x - m)^2) xs
    sqDiffs = sum sqDiffsList
    n = fromIntegral (length xs)

sampleStdDeviation :: Floating a => [a] -> a
sampleStdDeviation = sqrt . sampleVariance
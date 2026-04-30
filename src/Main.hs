import CustomProverTypes
import Prover.CustomProverState
import Prover.CustomProverPreprocessing
import Prover.Main.CustomProverProver
import Parser.CustomProverParser
import Control.Monad.State
import Prover.Main.CustomProverHelpers
import Prelude
import Data.Time.Clock (getCurrentTime, diffUTCTime)
import Control.Exception (evaluate)
import Control.DeepSeq (force)
import Metrics

main :: IO ()
main =
  do
    content <- readFile "../problems/gen_problems/invalid_problems.txt"
    let results = parseFile content
    (isValidResults, times) <- fmap unzip $ mapM (\tptp -> do
      start <- getCurrentTime
      let ast = extractFormula tptp
      let tableau = tableauForm (Not ast)
      let skolemised = evalState (skolemise tableau []) (SkolemSt 0)
      result <- evalStateT (processSequent (Sequent ([skolemised], []))) St {counter = 1, usedVariables = []}
      evaluate (force result)
      end <- getCurrentTime
      let elapsedTime = (diffUTCTime end start)
      return (result, elapsedTime)
      ) results
    let resAccuracy = accuracy isValidResults
    print (show resAccuracy)
    let secs = map realToFrac times :: [Double]
    print ("mean: " ++ (show (mean secs)))
    print("variance: " ++ (show (sampleVariance secs)))
    print ("std dev: " ++ (show (sampleStdDeviation secs)))
-- module Main where
import CustomProverTypes
import Prover.CustomProverState
import Prover.CustomProverPreprocessing
import Prover.Main.CustomProverProver
import Parser.CustomProverParser
import Control.Monad.State
import Prover.Main.CustomProverHelpers
import Prelude
import Data.Time.Clock (getCurrentTime, diffUTCTime)

main :: IO ()
main =
  do
    -- let input = "fof(test1, conjecture, ![X]: ?[Y]: p(X,Y))."
    -- let input = "fof(test4, conjecture, ![X]: ?[Y]: ![Z]: ?[W]: p(X,Y,Z,W))."
    -- let input = "fof(v1,conjecture, ![X]: (((p(X) => h(X)) & (p(X) => t(X))) => (p(X) => (h(X) & t(X)))) )."
    -- let tokens = tokenize input
    -- let (ast, _) = parseTPTP tokens
    -- let tableau = tableauForm (Not ast)
    -- print (show tableau)
    -- let skolemised = evalState (skolemise tableau []) (SkolemSt 0)
    -- -- print (skolemised)
    -- result <- evalStateT (processSequent (Sequent ([skolemised], []))) St {counter = 1, usedVariables = []}
    -- print (result)
    
    content <- readFile "../problems/minimal_problems.txt"
    let results = parseFile content
    print (length results)
    mapM_ print results
    start <- getCurrentTime
    isValidResults <- mapM (\tptp -> do
      let ast = extractFormula tptp
      let tableau = tableauForm (Not ast)
      let skolemised = evalState (skolemise tableau []) (SkolemSt 0)
      -- TODO: instatitate exist qunatifiers with fresh variables, skolemise if neccesary
      -- TODO: instantiate forall quantifiers with free variables
      -- result <- evalStateT (processSequent (Sequent ([], [ast]))) St {counter = 1, usedVariables = []}
      result <- evalStateT (processSequent (Sequent ([skolemised], []))) St {counter = 1, usedVariables = []}
      print result
      return result
      ) results
    end <- getCurrentTime
    let resAccuracy = accuracy isValidResults
    let elapsedTime = (diffUTCTime end start)
    print (show resAccuracy)
    print (show elapsedTime)
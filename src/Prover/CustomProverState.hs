module Prover.CustomProverState where
import CustomProverTypes
import Control.Monad.State

-- Types
-- ========
type M = StateT St IO
newtype SkolemSt = SkolemSt { skolemCounter :: Int }
type SkolemM = State SkolemSt
data St = St
  { counter :: Counter,
    usedVariables :: [Variable]
  }

-- Functions
-- ===========
freshSkolem :: SkolemM String
freshSkolem = do
  st <- get
  let i = skolemCounter st
  put (SkolemSt  (i + 1))
  return ("sk" ++ (show i))

fresh :: M String
fresh = do
  st <- get
  let i = counter st
  put st {counter = i + 1}
  let var = "c" ++ show (i)
  addVariable var
  vars <- gets usedVariables
  -- liftIO $ print (show vars)
  return var

addVariable :: Variable -> M ()
addVariable v = do
  st <- get
  put st {usedVariables = v : usedVariables st}
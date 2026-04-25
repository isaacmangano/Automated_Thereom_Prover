module CustomProverTypes where

-- Proving
-- ==========
newtype Sequent = Sequent ([Formula], [Formula])
type Counter = Int
type Variable = String
data Side = L | R deriving (Eq, Show)

-- Parsing
-- =========
data Term
  = Var String
  | Func String [Term]
  deriving (Eq, Show)

data Formula
  = Pred String [Term]
  | Not Formula
  | And Formula Formula
  | Or Formula Formula
  | Implies Formula Formula
  | Forall String Formula
  | Exists String Formula
  deriving (Eq, Show)
  
data TPTP
    = FOF String String Formula 
    deriving (Show)
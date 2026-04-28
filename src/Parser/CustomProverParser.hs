module Parser.CustomProverParser where
import CustomProverTypes
import Data.Char
import Prelude

tokenize :: String -> [String]
tokenize [] = []
tokenize (c : cs)
  | isSpace c = tokenize cs
  | c `elem` "().,&|~[]:" = [c] : tokenize cs
  | c == '=' && take 1 cs == ">" = "=>" : tokenize (drop 1 cs)
  | c == '!' = ["!"] ++ tokenize cs
  | c == '?' = ["?"] ++ tokenize cs
  | isAlpha c || c == '_' =
      let isIdent ch = isAlphaNum ch || ch == '_'
          (name, rest) = span isIdent cs
       in (c : name) : tokenize rest
  | otherwise = tokenize cs

type Parser a = [String] -> (a, [String])

parseTPTP :: Parser Formula
parseTPTP ("fof" : "(" : name : "," : role : "," : rest) =
  let (formula , rest') = parseFormula rest
    in case rest' of
      (")" : "." : rest'') ->
        (formula, rest'')
      _ -> error "Invalid fof syntax"
parseTPTP _ = error "Expected fof(...)"

-- TODO: combine with parse files etc fo one main function
extractFormula :: TPTP -> Formula
extractFormula (FOF _ _ f) = f

parseFormula :: Parser Formula
parseFormula = parseImplies

parseImplies :: Parser Formula
parseImplies tokens =
  let (left, rest) = parseOr tokens
   in case rest of
        ("=>" : rest') ->
          let (right, rest'') = parseImplies rest'
          --  in (Implies left right, rest'')
           in (Or (Not left) right, rest'')
        _ -> (left, rest)

parseOr :: Parser Formula
parseOr tokens =
  let (left, rest) = parseAnd tokens
   in case rest of
        ("|" : rest') ->
          let (right, rest'') = parseOr rest'
           in (Or left right, rest'')
        _ -> (left, rest)

parseAnd :: Parser Formula
parseAnd tokens =
  let (left, rest) = parseNot tokens
   in case rest of
        ("&" : rest') ->
          let (right, rest'') = parseAnd rest'
           in (And left right, rest'')
        _ -> (left, rest)

parseNot :: Parser Formula
parseNot ("~" : rest) =
  let (f, rest') = parseNot rest
   in (Not f, rest')
parseNot tokens = parseQuantifier tokens

parseQuantifier :: Parser Formula
parseQuantifier ("!" : "[" : rest) =
  let (vars, rest') = parseVarList rest
   in case rest' of
        (":" : rest'') ->
          let (body, rest''') = parseFormula rest''
           in (foldr Forall body vars, rest''')
        _ -> error "Invalid forall syntax"
parseQuantifier ("?" : "[" : rest) =
  let (vars, rest') = parseVarList rest
   in case rest' of
        (":" : rest'') ->
          let (body, rest''') = parseFormula rest''
           in (foldr Exists body vars, rest''')
        _ -> error "Invalid exists syntax"
parseQuantifier tokens = parseAtom tokens

parseVarList :: [String] -> ([String], [String])
parseVarList ("]" : rest) = ([], rest)
parseVarList (v : "," : rest) =
  let (vs, rest') = parseVarList rest
   in (v : vs, rest')
parseVarList (v : "]" : rest) = ([v], rest)
parseVarList _ = error "Invalid variable list"

-- parseQuantifier ("!" : "[" : v : "]" : ":" : rest) =
--   -- Parse the quantifier's body up to but not including top-level '->'.
--   -- Use parseOr so the quantifier binds tighter than '->' but still
--   -- allows conjunctions/disjunctions/negations inside its scope.
--   let (body, rest') = parseFormula rest
--    in (Forall v body, rest')
-- parseQuantifier ("?" : "[" : v : "]" : ":" : rest) =
--   let (body, rest') = parseFormula rest
--    in (Exists v body, rest')
-- parseQuantifier tokens = parseAtom tokens

parseAtom :: Parser Formula
parseAtom ("(" : rest) =
  let (f, rest') = parseFormula rest
   in case rest' of
        (")" : rest'') -> (f, rest'')
        _ -> error "Missing closing parenthesis"
parseAtom (name : "(" : rest) =
  let (terms, rest') = parseTerms rest
   in (Pred name terms, rest')
parseAtom (name : rest) =
  (Pred name [], rest)
parseAtom _ = error "Unexpected input"

parseTerms :: Parser [Term]
parseTerms tokens =
  let (t, rest) = parseTerm tokens
   in case rest of
        ("," : rest') ->
          let (ts, rest'') = parseTerms rest'
           in (t : ts, rest'')
        (")" : rest') -> ([t], rest')
        _ -> error "Invalid term list"

parseTerm :: Parser Term
parseTerm (name : "(" : rest) =
  let (args, rest') = parseTerms rest
   in (Func name args, rest')
parseTerm (name : rest) = (Var name, rest)
parseTerm _ = error "Invalid term"

-- Parse a single fof block string into a TPTP
parseSingle :: String -> TPTP
parseSingle input =
    let tokens = tokenize input
    in case tokens of
        ("fof" : "(" : name : "," : role : "," : rest) ->
            let (formula, rest') = parseFormula rest
            in FOF name role formula
        _ -> error "Expected fof(...)"

-- Split file content into individual fof(...). blocks
splitFOF :: String -> [String]
splitFOF content = go (lines content) [] []
  where
    go [] cur acc =
        let chunk = unlines (reverse cur)
        -- in if null (filter (not . all isSpace) chunk)
        in if all isSpace chunk
           then reverse acc
           else reverse (chunk : acc)
    go (l:ls) cur acc
        | take 3 l == "fof" = go ls [l] (finishChunk cur acc)
        | null cur           = go ls [] acc
        | otherwise          = go ls (l:cur) acc

    finishChunk [] acc  = acc
    finishChunk cur acc =
        let chunk = unlines (reverse cur)
        -- in if null (filter (not . all isSpace) chunk)
        in if all isSpace chunk
           then acc
           else chunk : acc

-- Parse whole file into [TPTP]
parseFile :: String -> [TPTP]
parseFile = map parseSingle . splitFOF


-- main :: IO ()
-- main = do
--   let input = "forall x . P(x) -> exists y . Q(x,y) & ~R(y)"
--   --   let input = "forall x . P(x) -> exists y . P(y)"
--   let tokens = tokenize input
--   --   print tokens

--   let (ast, _) = parseFormula tokens
--   print ast
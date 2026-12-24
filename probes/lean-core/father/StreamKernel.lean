import Father.Probability.Compact
import Father.UnifiedKernel

namespace Father.StreamKernel
open Lean (Json toJson)
open Lambda Probability Probability.Streaming
open UnifiedKernel

def compactEndpoint (value : Option Nat) : Json :=
  match value with
  | none => Json.mkObj [("zero",toJson true)]
  | some n => Json.mkObj [("zero",toJson false),("exponent",toJson (toString n)),
      ("meaning",toJson "2^(-exponent)")]

def execute (request : Json) : Except String (List (String × Json)) := do
  if (← natural request "version") != 1 then throw "unsupported IPC version"
  if (← (← request.getObjVal? "op").getStr?) != "score_counts" then
    throw "stream kernel only accepts score_counts"
  let program ← readCode request
  let fuel ← natural request "uniform_fuel" 256
  if fuel>100000 then throw "certificate fuel budget"
  let some [lo,hi,den] := detectUniform fuel program | throw "not a certified constant program; original context required"
  let some checked := checkedInterval lo hi den | throw "invalid constant conditional probabilities"
  let n0 ← natural request "zeros"
  let n1 ← natural request "ones"
  if n0+n1 > 1000000000000 then throw "physical count budget; pending"
  let len := (encode program).length
  let low ← weightedEnvelope checked.lower (1-checked.upper) n0 n1 len
  let high ← weightedEnvelope checked.upper (1-checked.lower) n0 n1 len
  return [("status",toJson "scored_full_prefix_factored"),("code",termCode program),
    ("zeros",toJson (toString n0)),("ones",toJson (toString n1)),
    ("conditional",interval checked),("prior_exponent",toJson (toString len)),
    ("exact_joint_lower",Json.mkObj [("zero_factor",rational checked.lower),("one_factor",rational (1-checked.upper)),
      ("zero_power",toJson (toString n0)),("one_power",toJson (toString n1)),("prior_exponent",toJson (toString len))]),
    ("exact_joint_upper",Json.mkObj [("zero_factor",rational checked.upper),("one_factor",rational (1-checked.lower)),
      ("zero_power",toJson (toString n0)),("one_power",toJson (toString n1)),("prior_exponent",toJson (toString len))]),
    ("joint_lower",compactEndpoint low.low),("joint_upper",compactEndpoint high.high),
    ("normalization",toJson "none; all other programs remain in unknown mass"),
    ("proof",toJson "constantScore_lower/upper, codeWeight_dyad, Span.sound; counts must match immutable observation prefix")]

def respond (request : Json) : Json :=
  let id := (request.getObjVal? "request_id").toOption.getD Json.null
  let common := [("version",toJson (1:Nat)),("request_id",id),("origin",toJson "derived"),
    ("external_events_added",toJson (0:Nat)),("semantics",toJson "lambda-semimeasure-v1"),
    ("execution_kernel",toJson "stream-v1")]
  match execute request with
  | .ok fields => Json.mkObj (common ++ [("ok",toJson true)] ++ fields)
  | .error reason => Json.mkObj (common ++ [("ok",toJson false),("status",toJson "pending_uninterpreted"),("reason",toJson reason)])

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj [("version",toJson (1:Nat)),("kind",toJson "ready"),
    ("semantics",toJson "lambda-semimeasure-v1"),("execution_kernel",toJson "stream-v1")]).compress)
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := match Json.parse line with
      | .ok value => respond value
      | .error reason => Json.mkObj [("ok",toJson false),("reason",toJson reason)]
    stdout.putStrLn response.compress
    stdout.flush

end Father.StreamKernel

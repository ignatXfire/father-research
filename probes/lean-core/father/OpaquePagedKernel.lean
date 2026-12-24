import Father.PagedKernel

/- A transport adapter only. The original VTerm machine and its semantics are
unchanged. Opaque strings avoid a host JSON depth bound on nested continuations.
The JSON codec remains an explicit engineering trust boundary, not a theorem
claim about Rust/SQLite. Old nested states are accepted for migration. -/
namespace Father.OpaquePagedKernel
open Lean (Json toJson)

def unwrap (request : Json) : Except String Json := do
  let fields ← request.getObj?
  let mut output : List (String × Json) := []
  for (key,value) in fields.toArray do
    if key=="state" then
      match value.getStr? with
      | .ok text =>
        -- Legacy pure-term strings are binary codes; opaque states are JSON.
        if text.startsWith "\"" || text.startsWith "[" then
          output := output ++ [(key,← Json.parse text)]
        else output := output ++ [(key,value)]
      | .error _ => output := output ++ [(key,value)]
    else output := output ++ [(key,value)]
  return Json.mkObj output

def respond (request : Json) : Json :=
  let common := [("version",toJson (1:Nat)),("request_id",(request.getObjVal? "request_id").toOption.getD Json.null),
    ("execution_kernel",toJson "paged-opaque-v1"),("semantics",toJson "lambda-semimeasure-v1"),
    ("origin",toJson "derived"),("external_events_added",toJson (0:Nat))]
  let result : Except String (List (String × Json)) := do
    let request ← unwrap request
    let fields ← PagedKernel.execute request
    pure (fields.map (fun (key,value) => (key,if key=="state" then toJson (Json.compress value) else value)))
  match result with
  | .ok fields => Json.mkObj (common ++ [("ok",toJson true)] ++ fields)
  | .error reason => Json.mkObj (common ++ [("ok",toJson false),("status",toJson "pending_uninterpreted"),("reason",toJson reason)])

def run : IO Unit := do
  let stdin ← IO.getStdin; let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj [("version",toJson (1:Nat)),("kind",toJson "ready"),
    ("semantics",toJson "lambda-semimeasure-v1"),("execution_kernel",toJson "paged-opaque-v1")]).compress)
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := match Json.parse line with
      | .ok request => respond request
      | .error reason => Json.mkObj [("ok",toJson false),("reason",toJson reason)]
    stdout.putStrLn response.compress
    stdout.flush
end Father.OpaquePagedKernel

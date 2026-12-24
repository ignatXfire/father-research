import Father.Language.TermMeta
import Father.Language.TermEvidence
import Lean.Data.Json

namespace Father.Kernel
open Lean (Json toJson)
open Lambda

def jsonTerm : Term → Json
  | .var i => toJson #[toJson (0 : Nat),toJson i]
  | .lam b => toJson #[toJson (1 : Nat),jsonTerm b]
  | .app f a => toJson #[toJson (2 : Nat),jsonTerm f,jsonTerm a]

def parseTerm : Nat → Json → Except String Term
  | 0,_ => .error "term JSON depth limit"
  | fuel+1,value => do
    match (← value.getArr?).toList with
    | [tag,index] =>
      match ← tag.getNat? with
      | 0 =>
        let i ← index.getNat?
        if i ≤ 4096 then pure (.var i) else throw "variable index technical cap"
      | 1 => pure (.lam (← parseTerm fuel index))
      | _ => throw "invalid unary term tag"
    | [tag,f,a] =>
      if (← tag.getNat?) = 2 then pure (.app (← parseTerm fuel f) (← parseTerm fuel a))
      else throw "invalid application tag"
    | _ => throw "invalid term arity"

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key
def nat (j : Json) (key : String) (fallback : Nat) : Except String Nat :=
  match (j.getObjVal? key).toOption with | none => pure fallback | some value => value.getNat?

def textBits (bits : List Bool) : String := String.ofList (bits.map (fun b => if b then '1' else '0'))
def parseBits (value : Json) : Except String (List Bool) := do
  let text ← value.getStr?
  if text.utf8ByteSize > 8192 then throw "bit decoder technical cap; source remains pending"
  if text.toList.all (fun c => c == '0' || c == '1') then pure (text.toList.map (· == '1'))
  else throw "unsupported bit-code format; raw source remains pending"

def checkedTerm (j : Json) : Except String Term := do
  let t ← parseTerm 32 j
  if nodes t > 256 then throw "term input node cap"
  if decide (Scoped 0 t) then pure t else throw "open term: unbound indices remain uninterpreted"

def resultTerm (t : Term) : Json := if height t ≤ 64 then jsonTerm t else Json.null

def execute (request : Json) : Except String (List (String × Json)) := do
  if (← (← field request "version").getNat?) != 1 then throw "unsupported protocol version"
  let operation ← (← field request "op").getStr?
  let fuel ← nat request "fuel" 100
  let limit ← nat request "node_limit" 128
  if fuel > 10000 || limit = 0 || limit > 256 then throw "execution technical cap"
  if operation == "generate" then
    let budget ← nat request "depth" 3
    let cap ← nat request "cap" 32
    if budget > 5 || cap > 128 then throw "generation technical cap"
    let proposals := generate budget 0 cap
    let rows := proposals.map (fun t => Json.mkObj [("term",jsonTerm t),("code",toJson (textBits (encode t))),
      ("closed",toJson (decide (Scoped 0 t)))])
    return [("status",toJson "bounded_generation"),("proposals",toJson rows.toArray),
      ("depth",toJson budget),("cap",toJson cap),("cap_reached",toJson (proposals.length == cap)),
      ("scope",toJson "finite constructive approximation; no probability assigned; not all possible terms")]
  let input ← if operation == "decode_run" then do
      let bits ← parseBits (← field request "bits")
      match decode bits with
      | none => throw "invalid/incomplete code or trailing bits; raw data retained"
      | some t =>
        if height t > 32 || nodes t > 256 then throw "decoded term resource cap; raw data retained"
        if decide (Scoped 0 t) then pure t else throw "decoded open term; not a closed computation"
    else if operation == "compose" then do
      let f ← checkedTerm (← field request "function")
      let a ← checkedTerm (← field request "argument")
      let term := Term.app f a
      if nodes term > 256 then throw "constructed term input cap"
      pure term
    else if operation == "compute" || operation == "quote" then checkedTerm (← field request "term")
    else throw "unsupported operation; no tool or external action capability"
  let common := [("input",jsonTerm input),("input_code",toJson (textBits (encode input))),
                 ("closed",toJson (decide (Scoped 0 input)))]
  if operation == "quote" then
    let quoted := quote input
    return common ++ [("status",toJson "constructed_data"),("term",resultTerm quoted),
      ("code",toJson (textBits (encode quoted))),("steps",toJson (0 : Nat)),
      ("output_json_elided",toJson (decide (height quoted > 64))),("reason",Json.null)]
  let result := runBounded fuel limit input
  let status := match result.status with | .done => "done" | _ => "incomplete"
  let reason := match result.status with | .done => Json.null | .fuel => toJson "fuel" | .size => toJson "node_limit"
  return common ++ [("status",toJson status),("reason",reason),("term",resultTerm result.term),
    ("code",toJson (textBits (encode result.term))),("steps",toJson result.steps),
    ("result_nodes",toJson (nodes result.term)),("output_json_elided",toJson (decide (height result.term > 64))),
    ("fuel",toJson fuel),("node_limit",toJson limit)]

def respond (request : Json) : Json :=
  let id := (request.getObjVal? "request_id").toOption.getD Json.null
  let common := [("version",toJson (1 : Nat)),("request_id",id),
    ("origin",toJson "derived"),("external_events_added",toJson (0 : Nat))]
  match execute request with
  | .ok values => Json.mkObj (common ++ [("ok",toJson true)] ++ values)
  | .error reason => Json.mkObj (common ++ [("ok",toJson false),
      ("status",toJson "pending_uninterpreted"),("reason",toJson reason)])

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj [("version",toJson (1 : Nat)),("kind",toJson "ready"),
    ("language",toJson "lambda-db-v1"),("term_prior",toJson "NOT_DEFINED")]).compress)
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := match Json.parse line with
      | .ok request => respond request
      | .error reason => Json.mkObj [("version",toJson (1 : Nat)),("request_id",Json.null),
          ("ok",toJson false),("origin",toJson "derived"),("external_events_added",toJson (0 : Nat)),
          ("status",toJson "pending_invalid_json"),("reason",toJson reason)]
    stdout.putStrLn response.compress
    stdout.flush

end Father.Kernel

import Father.Probability.CutConditioning
import Father.Kernel

namespace Father.UnifiedKernel
open Lean (Json toJson)
open Lambda Probability

def natural (request : Json) (name : String) (fallback : Nat := 0) : Except String Nat := do
  match request.getObjVal? name with
  | .error _ => pure fallback
  | .ok value =>
    match value.getStr? with
    | .ok text => match text.toNat? with | some n => pure n | none => throw ("invalid Nat string: "++name)
    | .error _ => value.getNat?

def bits (text : String) : Except String BitSeq := do
  if text.toList.all (fun c => c=='0'||c=='1') then pure (text.toList.map (·=='1'))
  else throw "non-binary code/context; bytes retained"

def bitField (request : Json) (name : String) (limit : Nat) : Except String BitSeq := do
  let text ← (← request.getObjVal? name).getStr?
  if text.utf8ByteSize > limit then throw "physical bit-input budget; pending"
  bits text

def termCode (term : Term) : Json := toJson (Kernel.textBits (encode term))
def readCode (request : Json) (name : String := "code") : Except String Term := do
  let cap ← natural request "max_code_bits" 65536
  if cap > 1048576 then throw "host code budget outside supported physical range"
  let code ← bitField request name cap
  match decode code with
  | none => throw "invalid complete Term code"
  | some term => if decide (Scoped 0 term) then pure term else throw "open Term"

def rational (q : Rat) : Json := Json.mkObj [("num",toJson (toString q.num)),("den",toJson (toString q.den))]
def interval (i : Interval) : Json := Json.mkObj [("lower",rational i.lower),("upper",rational i.upper)]
def readRational (value : Json) : Except String Rat := do
  let num ← (← value.getObjVal? "num").getStr?
  let den ← (← value.getObjVal? "den").getStr?
  let some n := num.toInt? | throw "invalid rational numerator"
  let some d := den.toNat? | throw "invalid rational denominator"
  if d=0 then throw "zero rational denominator"
  pure ((n : Rat)/(d : Rat))
def readInterval (value : Json) : Except String Interval := do
  let lo ← readRational (← value.getObjVal? "lower")
  let hi ← readRational (← value.getObjVal? "upper")
  if h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 then pure ⟨lo,hi,h.1,h.2.1,h.2.2⟩
  else throw "inconsistent interval; pending, no invented repair"

def rationalPair (index denominator : Nat) : Nat × Nat :=
  if index ≤ denominator then (index,denominator)
  else rationalPair (index-(denominator+1)) (denominator+1)
termination_by index
decreasing_by omega

def runQ (request : Json) (resume : Bool) : Except String (List (String × Json)) := do
  let program ← readCode request
  let fuel ← natural request "fuel" 256
  let limit ← natural request "node_limit" 65536
  if fuel>100000 || limit>1048576 || limit=0 then throw "execution physical budget"
  let initial ← if resume then pure program else do
    let context ← bitField request "context" (← natural request "max_context_bits" 65536)
    let precision ← natural request "precision" 0
    pure (.app program (contextData context precision))
  let result := runBounded fuel limit initial
  let common := [("output_code",termCode result.term),("steps",toJson result.steps),
    ("nodes",toJson (nodes result.term)),("input_code",termCode initial)]
  match result.status with
  | .fuel => return common ++ [("status",toJson "incomplete_fuel")]
  | .size => return common ++ [("status",toJson "incomplete_size")]
  | .done =>
    match interpretOutput result.term with
    | none => return common ++ [("status",toJson "invalid_output"),
        ("meaning",toJson "typed output rejected; not a false-world verdict; raw computation retained")]
    | some bounds => return common ++ [("status",toJson (if bounds.lower=bounds.upper then "done_exact" else "done_interval")),
        ("interval",interval bounds)]

def execute (request : Json) : Except String (List (String × Json)) := do
  if (← natural request "version" 0) != 1 then throw "unsupported IPC version"
  let op ← (← request.getObjVal? "op").getStr?
  if op=="enumerate" then
    let cursor ← natural request "cursor"
    let word := unrank cursor
    let next := [("next_cursor",toJson (toString (cursor+1))),("enumerated_code",toJson (Kernel.textBits word))]
    match decode word with
    | none => return next ++ [("status",toJson "enumerated_invalid_syntax")]
    | some term =>
      if decide (Scoped 0 term) then
        return next ++ [("status",toJson "enumerated_closed"),("code",termCode term),("prior",rational (prior term))]
      else return next ++ [("status",toJson "enumerated_open")]
  if op=="rational_candidate" then
    let cursor ← natural request "cursor"
    let (num,den) := rationalPair cursor 1
    let term := rationalProgram num num den
    return [("status",toJson "constructed_closed"),("code",termCode term),
      ("next_cursor",toJson (toString (cursor+1))),("prior",rational (prior term)),
      ("construction",toJson "unbounded rational diagonal, encoded as ordinary Lambda.Term")]
  if op=="derive_candidate" then
    let value ← readCode request "data_code"
    let term := Term.app (.lam (.var 0)) (.lam value)
    return [("status",toJson "constructed_closed"),("code",termCode term),("prior",rational (prior term)),
      ("construction",toJson "head application of identity to abstraction of acquired closed data")]
  if op=="classify" then
    let term ← readCode request
    let budget ← natural request "fuel" 256
    match detectUniform budget term with
    | none => return [("status",toJson "general_or_pending"),("code",termCode term)]
    | some values =>
      match values with
      | [lo,hi,den] =>
        match checkedInterval lo hi den with
        | none => return [("status",toJson "invalid_uniform_output"),("code",termCode term)]
        | some bounds => return [("status",toJson "uniform_conditional"),("interval",interval bounds),
            ("output_code",termCode (tuple values)),("code",termCode term),
            ("justification",toJson "detectUniform_sound: all arguments yield this canonical data by real reduction")]
      | _ => return [("status",toJson "invalid_uniform_output"),("code",termCode term)]
  if op=="q_evaluate" then runQ request false
  else if op=="q_resume" then runQ request true
  else if op=="refine" then
    let old ← readInterval (← request.getObjVal? "old")
    let proposed ← readInterval (← request.getObjVal? "proposed")
    match old.intersection proposed with
    | none => return [("status",toJson "pending_inconsistent_refinement"),("interval",interval old)]
    | some next => return [("status",toJson "refined"),("interval",interval next)]
  else if op=="score" then
    let record ← bitField request "record" (← natural request "max_context_bits" 1048576)
    let bounds ← readInterval (← request.getObjVal? "uniform")
    let program ← readCode request
    let budget ← natural request "uniform_fuel" 256
    let some values := detectUniform budget program | throw "uniform score has no checked program certificate"
    let [lo,hi,den] := values | throw "invalid uniform tuple"
    let some checked := checkedInterval lo hi den | throw "invalid uniform probabilities"
    if bounds.lower != checked.lower || bounds.upper != checked.upper then throw "uniform score/program mismatch"
    let likelihood := constantScore bounds record
    return [("status",toJson "scored"),("likelihood",interval likelihood),("record_bits",toJson record.length)]
  else if op=="score_cache" then
    let record ← bitField request "record" (← natural request "max_context_bits" 1048576)
    let values ← (← request.getObjVal? "bounds").getArr?
    let bounds ← values.toList.mapM readInterval
    return [("status",toJson "scored"),("likelihood",interval (cacheScore bounds record)),("record_bits",toJson record.length)]
  else if op=="mixture" then
    let items ← (← request.getObjVal? "items").getArr?
    let mut pool : List (Term × Interval) := []
    let mut rows : List (String × Interval × Rat) := []
    let mut zeroPool : List (Term × Interval) := []
    let mut onePool : List (Term × Interval) := []
    let mut best : Option (String × Rat) := none
    for item in items do
      let term ← readCode item
      if pool.any (fun old => old.1==term) then throw "duplicate syntax in probability pool"
      let bounds ← readInterval (← item.getObjVal? "likelihood")
      let next ← match item.getObjVal? "conditional" with
        | .ok value => readInterval value
        | .error _ => pure Interval.unknown
      let weight := prior term
      let code := Kernel.textBits (encode term)
      pool := pool ++ [(term,bounds)]
      zeroPool := zeroPool ++ [(term,bounds.mul (next.bit false))]
      onePool := onePool ++ [(term,bounds.mul (next.bit true))]
      rows := rows ++ [(code,bounds,weight)]
      let contribution := weight*bounds.lower
      match best with
      | none => best := some (code,contribution)
      | some (_,previous) => if previous<contribution then best := some (code,contribution)
    let low := poolLower pool
    let high := poolUpper pool
    let priorMass := priorSum (pool.map Prod.fst)
    let tail := 1-priorMass
    if tail<0 then throw "Kraft certificate violation; stop, no normalization repair"
    let upper := high+tail
    let prediction (child : List (Term × Interval)) : Json :=
      if low>0 then
        Json.mkObj [("lower",rational (poolLower child/upper)),
          ("upper",rational (min 1 ((poolUpper child+tail)/low)))]
      else interval Interval.unknown
    let rendered := rows.map fun (code,bounds,weight) =>
      let lo := weight*bounds.lower
      let hi := weight*bounds.upper
      let posterior := if low>0 then
        Json.mkObj [("lower",rational (lo/upper)),("upper",rational (min 1 (hi/low)))]
        else interval Interval.unknown
      Json.mkObj [("code",toJson code),("prior",rational weight),("joint_lower",rational lo),
        ("joint_upper",rational hi),("posterior_bounds",posterior)]
    return [("status",toJson (if low>0 then "bounded_support" else "pending_denominator")),
      ("mixture_lower",rational low),("mixture_upper",rational upper),
      ("explored_prior",rational priorMass),("unexplored_prior_upper",rational tail),
      ("rows",toJson rendered.toArray),("work_suggestion",toJson (best.map Prod.fst)),
      ("next_bit_0",prediction zeroPool),("next_bit_1",prediction onePool),
      ("prediction_context",toJson "same observation prefix; lower/upper conditional ratios with unseen tail"),
      ("work_rule",toJson "temporary scheduling: largest computed lower contribution; all hypotheses retained"),
      ("normalization",toJson "none over finite pool; conditional intervals include unknown tail")]
  else if op=="project_frame" then
    let key ← natural request "key"
    let payload ← bitField request "payload" (← natural request "max_context_bits" 1048576)
    return [("status",toJson "frame_encoded"),("bits",toJson (Kernel.textBits (frame key payload)))]
  else Kernel.execute request

def respond (request : Json) : Json :=
  let id := (request.getObjVal? "request_id").toOption.getD Json.null
  let common := [("version",toJson (1 : Nat)),("request_id",id),("origin",toJson "derived"),
    ("external_events_added",toJson (0 : Nat)),("semantics",toJson "lambda-semimeasure-v1")]
  match execute request with
  | .ok fields => Json.mkObj (common ++ [("ok",toJson true)] ++ fields)
  | .error reason => Json.mkObj (common ++ [("ok",toJson false),("status",toJson "pending_uninterpreted"),("reason",toJson reason)])

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj [("version",toJson (1 : Nat)),("kind",toJson "ready"),
    ("language",toJson "lambda-db-v1"),("semantics",toJson "lambda-semimeasure-v1")]).compress)
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := match Json.parse line with
      | .ok value => respond value
      | .error reason => Json.mkObj [("version",toJson (1 : Nat)),("ok",toJson false),
        ("origin",toJson "derived"),("external_events_added",toJson (0 : Nat)),
        ("status",toJson "pending_invalid_json"),("reason",toJson reason)]
    stdout.putStrLn response.compress
    stdout.flush

end Father.UnifiedKernel

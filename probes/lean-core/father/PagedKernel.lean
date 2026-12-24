import Father.Probability.Paged
import Father.Probability.Certificate
import Father.Probability.UniformCertificate
import Father.StreamKernel
import Father.UnifiedKernel

namespace Father.PagedKernel
open Lean (Json toJson)
open Lambda Probability Probability.Paged UnifiedKernel

/-- A composition of acquired ordinary lambda data. This engineering proposer
does not encode an expected observation or assert that the structure is useful. -/
def contextualProgram (empty yes no : Term) : Term :=
  let cons := Term.lam (.lam (.app (.app (.var 1) yes) no))
  let selector := Term.lam (.lam (.app (.app (.var 1) empty) cons))
  .lam (.app (.var 0) selector)

def pack (t : VTerm) : Json :=
  match strip t with
  | some plain => termCode plain
  | none => match t with
    | .var i => toJson #[toJson (0:Nat),toJson i]
    | .lam b => toJson #[toJson (1:Nat),pack b]
    | .app f a => toJson #[toJson (2:Nat),pack f,pack a]
    | .data s n => toJson #[toJson (3:Nat),toJson s,toJson n]
    | .fold s n nil cons => toJson #[toJson (4:Nat),toJson s,toJson n,pack nil,pack cons]

def unpack : Nat → Nat → Json → Except String VTerm
  | 0,_,_ => throw "virtual syntax depth budget; continuation retained"
  | fuel+1,len,value => do
      match value.getStr? with
      | .ok code =>
        if code.length>1048576 then throw "residual code budget"
        let some plain := decode (← bits code) | throw "invalid residual code"
        return embed plain
      | .error _ =>
        let xs ← value.getArr?
        let tag ← (xs[0]?.getD Json.null).getNat?
        match tag,xs.size with
        | 0,2 => return .var (← xs[1]!.getNat?)
        | 1,2 => return .lam (← unpack fuel len xs[1]!)
        | 2,3 => return .app (← unpack fuel len xs[1]!) (← unpack fuel len xs[2]!)
        | 3,3 =>
          let s ← xs[1]!.getNat?; let n ← xs[2]!.getNat?
          if s+n>len then throw "history reference outside immutable context"
          return .data s n
        | 4,5 =>
          let s ← xs[1]!.getNat?; let n ← xs[2]!.getNat?
          if s+n>len then throw "history fold outside immutable context"
          return .fold s n (← unpack fuel len xs[3]!) (← unpack fuel len xs[4]!)
        | _,_ => throw "invalid virtual syntax"

def virtualScoped : Nat → VTerm → Bool
  | n,.var i => i<n
  | n,.lam b => virtualScoped (n+1) b
  | n,.app f a | n,.fold _ _ f a => virtualScoped n f && virtualScoped n a
  | _,.data _ _ => true

def countsCertificate (request : Json) : Except String (List (String × Json)) := do
  let program ← readCode request
  let fuel ← natural request "uniform_fuel" 256
  let n0 ← natural request "zeros"; let n1 ← natural request "ones"
  if fuel>100000 || n0+n1>1000000000000 then throw "physical certificate budget"
  if closed : Scoped 0 program then
    match found : detectUniform fuel program with
    | none => throw "not a certified constant; actual context required"
    | some values =>
      match hv : values with
      | [lo,hi,den] =>
        match hc : checkedInterval lo hi den with
        | none => throw "invalid constant interval"
        | some checked =>
          let countRequest := Json.mkObj [("version",toJson (1:Nat)),("op",toJson "score_counts"),
            ("code",termCode program),("uniform_fuel",toJson fuel),("zeros",toJson (toString n0)),("ones",toJson (toString n1)),
            ("max_code_bits",(request.getObjVal? "max_code_bits").toOption.getD (toJson (65536:Nat)))]
          let fields ← StreamKernel.execute countRequest
          let fields := fields.filter (fun field => field.1!="proof")
          if singleton : checked.lower=checked.upper then
            have typed : interpretOutput (tuple [lo,hi,den])=some checked := by simp [interpretOutput,tuple_roundtrip,hc]
            let certificate ← certifyCounts fuel program [lo,hi,den] checked closed (by simpa [hv] using found) typed singleton n0 n1
            return fields ++ [("q_certificate",toJson true),("Q_lower",StreamKernel.compactEndpoint certificate.low),
              ("proof",toJson "CountsQCertificate.sound; Q_upper_one; requires original-prefix counts; same ALL-closed-program Q")]
          else return fields ++ [("q_certificate",toJson false),
            ("proof",toJson "non-singleton constant interval retained; not promoted to Q certificate")]
      | _ => throw "invalid constant tuple"
  else throw "open program"

def execute (request : Json) : Except String (List (String × Json)) := do
  if (← natural request "version") != 1 then throw "unsupported IPC version"
  let op ← (← request.getObjVal? "op").getStr?
  if op=="certify_counts" then
    return ← countsCertificate request
  if op=="contextual_candidate" then
    let first ← readCode request "first_code"
    let second ← readCode request "second_code"
    let term := contextualProgram first first second
    return [("status",toJson "constructed_closed"),("code",termCode term),
      ("construction",toJson "ordinary lambda composition: context Church-list elimination with acquired data; no supplied answer")]
  if op=="certify_prefix" then
    let program ← readCode request
    let front ← bitField request "record_prefix" 64
    let length ← natural request "record_length"
    if length<front.length then throw "record prefix exceeds actual record length"
    let stage ← natural request "stage" 64
    if stage>512 then throw "finite certificate stage budget"
    let certificate := certifyPrefix program front stage
    let lower := if length=front.length then certificate.bounds.lower else 0
    return [("status",toJson "certified_general_prefix"),("code",termCode program),
      ("record_prefix",toJson (Kernel.textBits front)),("record_length",toJson (toString length)),
      ("stage",toJson stage),("likelihood",interval certificate.bounds),
      ("whole_record_lower",rational lower),("whole_record_upper",rational certificate.bounds.upper),
      ("Q_lower",rational (prior program*lower)),("Q_upper",rational 1),
      ("support_changed",toJson (lower>0 || certificate.bounds.upper<1)),
      ("unknown_suffix",toJson (decide (length>front.length))),
      ("proof",toJson "certifyPrefix/program_path_upper/lower/component_Q_lower; source prefix identity checked by host; no pool normalization")]
  let length ← natural request "context_length"
  if length>1000000000000 then throw "physical context-reference budget"
  let fuel ← natural request "fuel" 128
  let limit ← natural request "node_limit" 65536
  if fuel>100000 || limit>1048576 || limit=0 then throw "execution budget"
  let term ← if op=="paged_start" then do
      let program ← readCode request
      let precision ← natural request "precision"
      if precision>100000 then throw "Church precision construction budget; pending"
      pure (input program length precision)
    else if op=="paged_resume" then unpack 512 length (← request.getObjVal? "state")
    else throw "paged worker only accepts paged_start/paged_resume"
  if !(virtualScoped 0 term) then throw "open virtual continuation"
  let offset ← natural request "page_offset"
  let page ← match request.getObjVal? "page_bits" with
    | .ok value => bits (← value.getStr?)
    | .error _ => pure []
  if page.length>65536 || offset+page.length>length then throw "physical page range budget"
  let vector := page.toArray
  let read (i : Nat) : Option Bool := if i<offset then none else vector[i-offset]?
  let result := Paged.run read fuel limit term
  let common := [("state",pack result.term),("ticks",toJson result.ticks),
    ("virtual_nodes",toJson (Paged.nodes result.term)),("context_length",toJson (toString length)),
    ("page_offset",toJson (toString offset)),("page_bits",toJson page.length),
    ("proof",toJson "erase_input; tick_sound; run_done_original; resume_trace; requires immutable source/page identity")]
  match result.halt with
  | .fuel => return common ++ [("status",toJson "incomplete_fuel")]
  | .size => return common ++ [("status",toJson "incomplete_size")]
  | .page n => return common ++ [("status",toJson "incomplete_page"),("needed_offset",toJson (toString n))]
  | .done =>
    match strip result.term with
    | none => return common ++ [("status",toJson "pending_virtual_output"),
        ("reason",toJson "normal lambda data still contain history references; not a probabilistic refutation")]
    | some output =>
      match interpretOutput output with
      | none => return common ++ [("status",toJson "invalid_output"),("output_code",termCode output)]
      | some bounds => return common ++ [("status",toJson (if bounds.lower=bounds.upper then "done_exact" else "done_interval")),
          ("interval",interval bounds),("output_code",termCode output)]

def respond (request : Json) : Json :=
  let common := [("version",toJson (1:Nat)),("request_id",(request.getObjVal? "request_id").toOption.getD Json.null),
    ("execution_kernel",toJson "paged-v1"),("semantics",toJson "lambda-semimeasure-v1"),
    ("origin",toJson "derived"),("external_events_added",toJson (0:Nat))]
  match execute request with
  | .ok fields => Json.mkObj (common ++ [("ok",toJson true)] ++ fields)
  | .error reason => Json.mkObj (common ++ [("ok",toJson false),("status",toJson "pending_uninterpreted"),("reason",toJson reason)])

def run : IO Unit := do
  let stdin ← IO.getStdin; let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj [("version",toJson (1:Nat)),("kind",toJson "ready"),
    ("semantics",toJson "lambda-semimeasure-v1"),("execution_kernel",toJson "paged-v1")]).compress)
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := match Json.parse line with
      | .ok request => respond request
      | .error reason => Json.mkObj [("ok",toJson false),("reason",toJson reason)]
    stdout.putStrLn response.compress
    stdout.flush

end Father.PagedKernel

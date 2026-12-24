import Father.Experience.State
import Father.Experience.Support
import Father.Search.Reuse

namespace Father.Continuous
open Lean Language Search Composition Evidence Experience Experience.Deterministic DAG DAGJson

def primitives : List Expr := [.identity,.invert,.rotate 1,.rotate 2,.rotate 3,.rotate 4]
def irrelevantSeeds : List Expr :=
  [.seq .identity (.xorMask [false]),.seq (.xorMask [true]) .invert]
def limits (cap : Nat) : Limits := ⟨2,5,20,cap⟩
def horizon : Nat := 64
def resolveEvent (id : Nat) : Option (Fin horizon) :=
  if bounded : id < horizon then some ⟨id,bounded⟩ else none

structure Raw where
  world : String
  eventId : Nat
  sourceId : Nat
  delivery : Nat
  origin : Origin
  dependencies : List Nat
  before : BitSeq
  after : BitSeq
  visible : BitSeq
  action : Nat
  original : Json
  payload : BitSeq := []

def frame (xs : BitSeq) : BitSeq := List.replicate xs.length true ++ [false] ++ xs
def pack (raw : Raw) : BitSeq :=
  true :: (frame raw.before ++ frame raw.after ++ frame raw.visible ++
    frame (List.replicate raw.action true))

def field? (j : Json) (name : String) : Option Json := (j.getObjVal? name).toOption
def optionalText (j : Json) (name : String) (fallback : String := "") : Except String String :=
  match field? j name with | none => pure fallback | some v => v.getStr?
def optionalNat (j : Json) (name : String) (fallback : Nat := 0) : Except String Nat :=
  match field? j name with | none => pure fallback | some v => v.getNat?
def checked (value : Except String α) : IO α :=
  match value with | .ok v => pure v | .error e => throw (IO.userError e)
def readBits (s : String) : Except String BitSeq := do
  if s.toList.all (fun c => c == '0' || c == '1') then
    pure (s.toList.map (fun c => c == '1'))
  else throw "nonbinary raw signal"
def bitsText (xs : BitSeq) : String := String.ofList (xs.map (fun b => if b then '1' else '0'))

def parseRaw (j : Json) : Except String Raw := do
  let world ← (← j.getObjVal? "world").getStr?
  let id ← (← j.getObjVal? "event_id").getNat?
  let source ← (← j.getObjVal? "source_id").getNat?
  let before ← readBits (← (← j.getObjVal? "input").getStr?)
  let after ← readBits (← (← j.getObjVal? "output").getStr?)
  let visible ← readBits (← optionalText j "mask" (bitsText (List.replicate before.length true)))
  if before.length > 8192 then throw "technical signal length cap exceeded; raw command retained"
  if before.length != after.length || visible.length != before.length then
    throw "full output/mask length mismatch; raw command retained"
  let origin ← match (← optionalText j "origin" "external") with
    | "external" => pure Origin.external
    | "intervention" => pure Origin.intervention
    | "derived" => pure Origin.derived
    | _ => throw "unregistered origin"
  let dependencies ← match field? j "dependencies" with
    | none => pure []
    | some ds => (← ds.getArr?).toList.mapM Json.getNat?
  let action ← optionalNat j "action"
  if action > 1 then throw "action outside preregistered channel alphabet"
  let delivery ← optionalNat j "delivery"
  let raw : Raw := ⟨world,id,source,delivery,origin,dependencies,
    before,after,visible,action,j,[]⟩
  pure {raw with payload := pack raw}

def asEvent (context : Nat) (raw : Raw) : Event :=
  ⟨raw.eventId,raw.sourceId,context,raw.delivery,toString (hash (bitsText raw.payload)),
    raw.payload,raw.origin,raw.dependencies⟩

def admissible (raw : Raw) : Bool :=
  raw.origin != .derived && raw.dependencies.isEmpty &&
    (raw.sourceId == 11 || raw.sourceId == 12) && raw.eventId < horizon

def canonical (history : List Raw) : List Raw :=
  history.foldl (fun found raw =>
    if admissible raw && !(found.any (fun old => old.eventId == raw.eventId)) then found ++ [raw]
    else found) []

def agrees (p : Expr) (raw : Raw) : Bool :=
  let predicted := eval p raw.before
  predicted.length == raw.after.length &&
    ((predicted.zip raw.after).zip raw.visible).all
      (fun ((a,b),visible) => !visible || a == b)

/-- Exact compression of the observed equality test: all other outcomes map to
an impossible-to-confuse sentinel. Query distributions still use full raw outputs.
This is not a model that assigns a hand chosen positive likelihood to a mismatch. -/
def equalityToken (consistent : Bool) (payload : BitSeq) : BitSeq :=
  if consistent then payload else [false]

theorem equalityToken_exact (consistent : Bool) (tail : BitSeq) :
    equalityToken consistent (true :: tail) = true :: tail ↔ consistent = true := by
  cases consistent <;> simp [equalityToken]

abbrev Cache := Array (Array (Option Bool))
def cachedAgreement (cache : Cache) (hypothesis key : Nat) : Bool :=
  ((cache[hypothesis]?.getD #[])[key]?.getD none).getD false

def prediction (master : List Expr) (cache : Cache) (samples : List Raw)
    (h : Fin master.length) (key : Fin horizon) : BitSeq :=
  match samples.find? (fun raw => raw.eventId == key.val) with
  | none => []
  | some raw => equalityToken (cachedAgreement cache h.val key.val) raw.payload

theorem cached_payload_exact (cache : Cache) (h key : Nat) (tail : BitSeq) :
    equalityToken (cachedAgreement cache h key) (true :: tail) = true :: tail ↔
      cachedAgreement cache h key = true := equalityToken_exact _ _

/-- The adapter obligation is explicit: cached compatibility must equal the raw
full-length masked test. The IO table builder is independently checked finitely. -/
theorem canonical_row_exact (master : List Expr) (cache : Cache) (samples : List Raw)
    (h : Fin master.length) (key : Fin horizon) (raw : Raw) (tail : BitSeq)
    (found : samples.find? (fun r => r.eventId == key.val) = some raw)
    (leading : raw.payload = true :: tail)
    (correct : cachedAgreement cache h.val key.val = agrees (master.get h) raw) :
    prediction master cache samples h key = raw.payload ↔ agrees (master.get h) raw = true := by
  simp only [prediction, found]
  rw [correct, leading]
  exact equalityToken_exact _ _

def prior (active : List Nat) (h : Fin n) : Nat := if h.val ∈ active then 1 else 0

theorem retained_prior (old proposed : List Nat) (h : Fin n)
    (member : h.val ∈ old) (retained : ∀ id ∈ old, id ∈ proposed) :
    prior proposed h = prior old h := by
  simp [prior,member,retained h.val member]
def model (master : List Expr) (active : List Nat) (cache : Cache) (samples : List Raw) : Model master.length horizon :=
  FiniteReplay.model (prediction master cache samples) resolveEvent (prior active)

def replayFast (master : List Expr) (active : List Nat) (cache : Cache) (samples : List Raw)
    (context : Nat) (history : List Raw) : ContextState (model master active cache samples) :=
  let p := prediction master cache samples
  processUsing (fastStep p resolveEvent (prior active))
    (fastStep_eq p resolveEvent (prior active))
    (empty (model master active cache samples) ⟨context,[11,12]⟩)
    (history.map (asEvent context))

structure SearchState where
  basis : List Expr
  cap : Nat
  machine : Bounded.Machine basis (limits cap)
  used : Nat := 0

def searchStart (basis : List Expr) (cap : Nat) : SearchState :=
  ⟨basis,cap,⟨Bounded.empty basis (limits cap),.seeds basis.attach,0⟩,0⟩

structure Context where
  world : String
  id : Nat
  history : List Raw := []
  active : List Nat
  search : SearchState
  weights : List Nat := []
  accepted : List Nat := []
  pending : List Json := []
  feasible : Bool := true
  family : List Expr := []
  operations : List String := []
  cache : Cache := #[]
  evaluations : Nat := 0
  astVisits : Nat := 0
  cacheHits : Nat := 0
  cutoff : Bool := false

structure Learner where
  master : List Expr
  contexts : List Context := []
  library : List Expr := []
  dictionary : List RawNode := []
  roots : List Nat := []
  journal : List Json := []
  mode : String := "PERSISTENT"
  workPerEvent : Nat := 256
  workLimit : Nat := 2048
  maxActive : Nat := 128
  globalWork : Nat := 0
  evaluationLimit : Nat := 20000

initialize traceEnabled : IO.Ref Bool ← IO.mkRef true

def emit (kind : String) (fields : List (String × Json)) : IO Unit := do
  unless ← traceEnabled.get do return
  let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj (("kind",toJson kind)::fields)).compress)
  stdout.flush

def require (message : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError message)

def indices (master programs : List Expr) : List Nat :=
  (programs.filterMap (fun p => master.findIdx? (fun q => p == q))).eraseDups

def supportJson (master : List Expr) (active weights : List Nat) : Json :=
  .arr ((active.filterMap (fun id =>
    match master[id]? with
    | none => none
    | some p => some (Json.mkObj [("id",toJson id),("expr",treeJson p),
      ("prior",toJson (1 : Nat)),("mass",toJson (weights[id]?.getD 0))]))).toArray)

def statusText : IngestStatus → String
  | .applied => "applied"
  | .duplicate => "duplicate"
  | .pending reason => "pending:" ++ reprStr reason

def pendingJson (receipts : List Receipt) : List Json :=
  receipts.reverse.map (fun receipt => Json.mkObj [("event_id",toJson receipt.event.eventId),
    ("reason",toJson (reprStr receipt.reason))])

def isImpossible (receipt : Receipt) : Bool :=
  match receipt.reason with | .core .impossibleObservation => true | _ => false

def hasUnmodeledExternal (receipt : Receipt) : Bool := receipt.event.origin != .derived

def prepareCache (master : List Expr) (limit : Nat) (context : Context)
    (samples : List Raw) : IO Context := do
  let mut next := context
  for id in context.active do
    for raw in samples do
      let row := next.cache[id]?.getD (Array.replicate horizon none)
      match row[raw.eventId]?.getD none with
      | some _ => next := {next with cacheHits := next.cacheHits+1}
      | none =>
        if next.evaluations ≥ limit then return {next with cutoff := true}
        if let some program := master[id]? then
          let value := agrees program raw
          next := {next with
            cache := next.cache.set! id (row.set! raw.eventId (some value))
            evaluations := next.evaluations+1
            astVisits := next.astVisits+nodes program}
  return next

def assignView (master : List Expr) (context : Context)
    (samples : List Raw) (view : ContextState (model master context.active context.cache samples)) : Context :=
  let weights := fastBelief (prediction master context.cache samples) resolveEvent (prior context.active) view.evidence
  let feasible := !view.pending.any hasUnmodeledExternal
  let survivors := context.active.filterMap (fun id =>
    if 0 < weights[id]?.getD 0 then master[id]? else none)
  let family := if feasible && samples.all (fun r => r.visible.all id) then
      match survivors with
      | [] => []
      | first :: rest =>
        let minimum := rest.foldl (fun n p => min n (bytes (treeJson p))) (bytes (treeJson first))
        survivors.filter (fun p => bytes (treeJson p) == minimum)
    else []
  {context with
    weights := weights
    accepted := (ledger view.evidence).map Fin.val
    pending := pendingJson view.pending
    feasible := feasible
    family := family}

def getContext (learner : Learner) (world : String) : IO (Learner × Context) := do
  match learner.contexts.find? (fun c => c.world == world) with
  | some context => pure (learner,context)
  | none =>
    let library := if learner.mode == "RESET" then [] else learner.library
    let offered := dedup (primitives ++ library)
    let basis := offered.take learner.maxActive
    let active := indices learner.master basis
    let context : Context := {
      world := world
      id := learner.contexts.length
      active := active
      search := searchStart basis learner.maxActive
      cache := Array.replicate learner.master.length (Array.replicate horizon none)}
    let samples : List Raw := []
    let context := assignView learner.master context samples
      (replayFast learner.master active context.cache samples context.id [])
    emit "context_opened" [("world",toJson world),("context_id",toJson context.id),
      ("library_seed_count",toJson (basis.filter (fun p => p ∉ primitives)).length),
      ("omitted_basis_seeds",toJson (offered.length-basis.length)),
      ("support",supportJson learner.master active context.weights),
      ("probability_scope",toJson "conditional on declared active finite support; not full-master posterior")]
    pure ({learner with contexts := learner.contexts ++ [context]},context)

def replaceContext (learner : Learner) (context : Context) : Learner :=
  {learner with contexts := learner.contexts.map (fun c => if c.id == context.id then context else c)}

def learnLibrary (learner : Learner) : IO Learner := do
  if learner.mode != "PERSISTENT" then return learner
  let solved := learner.contexts.filter (fun c => !c.family.isEmpty)
  if solved.length < 2 then return learner
  let families := (solved.reverse.take 2).map Context.family
  let proposals := Reuse.commonFragments families
  let mut result := learner
  for fragment in proposals do
    if result.library.length < 8 && fragment ∉ result.library && fragment ∈ result.master then
      let (nodes,root) := compile result.dictionary fragment
      require "library DAG certificate failed" ((certify nodes root fragment).isSome)
      result := {result with library := result.library ++ [fragment],dictionary := nodes,roots := result.roots ++ [root]}
      emit "library" [("new_tree",treeJson fragment),("trees",.arr ((result.library.map treeJson).toArray)),
        ("dictionary",graphJson result.dictionary result.roots),
        ("external_events_added",toJson (0 : Nat)),
        ("lineage",.arr (((solved.reverse.take 2).map (fun c => Json.mkObj
          [("world",toJson c.world),("events",toJson c.accepted),
           ("parent_program_ids",toJson (c.family.map structuralId))])).toArray)),
        ("serialized_bytes",toJson (bytes (graphJson result.dictionary result.roots))),
        ("compile_tree_nodes",toJson (Composition.nodes fragment)),
        ("certificate_graph_nodes",toJson nodes.length),
        ("scope",toJson "derived proposal library; no Bayesian mass bonus and no fresh evidence")]
  return result

def expandContext (learner : Learner) (context : Context) : IO (Learner × Context) := do
  let allowance := min learner.workPerEvent (learner.workLimit-context.search.used)
  if allowance == 0 then return (learner,context)
  let result := Bounded.run allowance context.search.machine
  let programs := result.machine.pool.candidates.map Bounded.Candidate.program
  let active := (context.active ++ indices learner.master programs).eraseDups
  require "support expansion dropped a master index" (context.active.all (fun id => id ∈ active))
  require "unregistered support index" (active.all (fun id => id < learner.master.length))
  require "expanded support exceeds declared cap" (active.length ≤ learner.maxActive)
  let searched : Context := {context with search := {context.search with
    machine := result.machine
    used := context.search.used+result.ticks}}
  let learner := {learner with globalWork := learner.globalWork+result.ticks}
  emit "search" [("world",toJson context.world),("context_id",toJson context.id),("scope",toJson "global"),
    ("delta_work",toJson result.ticks),("cumulative_work",toJson learner.globalWork),
    ("context_work",toJson searched.search.used),("work_limit",toJson learner.workLimit),
    ("generated",toJson result.machine.generated),("accepted",toJson result.machine.pool.size),
    ("delta_generated",toJson (result.machine.generated-context.search.machine.generated)),
    ("stop_reason",toJson (reprStr result.reason)),("work_per_event",toJson learner.workPerEvent)]
  if active == context.active then return (learner,searched)
  let samples := canonical context.history
  let proposed : Context := {searched with active := active}
  let expanded ← prepareCache learner.master learner.evaluationLimit proposed samples
  if expanded.cutoff then
    emit "evaluation_cutoff" [("world",toJson context.world),("retained_raw",toJson true),
      ("phase",toJson "expansion"),("evaluations",toJson expanded.evaluations)]
    return (learner,{searched with
      cutoff := true
      evaluations := expanded.evaluations
      astVisits := expanded.astVisits
      feasible := false
      operations := searched.operations ++ ["evaluation_budget_cutoff"]})
  require "cache preparation changed support" (expanded.active == active)
  let replayed := replayFast learner.master expanded.active expanded.cache samples context.id context.history
  let expanded := assignView learner.master expanded samples replayed
  require "expansion changed raw journal" (replayed.rawJournal.length == context.history.length)
  emit "expansion" [("world",toJson context.world),("context_id",toJson context.id),
    ("previous_support",supportJson learner.master context.active context.weights),
    ("support",supportJson learner.master active expanded.weights),
    ("old_posterior_reused",toJson false),("master_prior",toJson "one per syntax; restricted to declared active set"),
    ("replayed_ids",toJson ((canonical context.history).map Raw.eventId)),
    ("raw_delivery_ids",toJson (context.history.map Raw.eventId)),
    ("total",toJson expanded.weights.sum),
    ("accepted_ids",toJson expanded.accepted),("pending",.arr expanded.pending.toArray),
    ("full_history_feasible",toJson expanded.feasible),
    ("probability_scope",toJson "canonical replay from master prior restricted to new finite active support")]
  return (learner,expanded)

def observe (learner : Learner) (raw : Raw) : IO Learner := do
  let (learner,context) ← getContext learner raw.world
  let freshCanonical := admissible raw &&
    !((canonical context.history).any (fun old => old.eventId == raw.eventId))
  let all := context.history ++ [raw]
  let samples := canonical all
  let prepared ← if context.cutoff then pure context else prepareCache learner.master learner.evaluationLimit context samples
  if prepared.cutoff then
    let frozen := {prepared with
      history := all
      feasible := false
      pending := context.pending ++ [Json.mkObj [("event_id",toJson raw.eventId),("reason",toJson "evaluation_budget_cutoff")]]}
    emit "evaluation_cutoff" [("world",toJson raw.world),("raw",raw.original),("retained_raw",toJson true),
      ("phase",toJson "observe"),("evaluations",toJson frozen.evaluations),
      ("full_history_feasible",Json.null),("deferred_event_ids",toJson [raw.eventId]),
      ("pending",.arr frozen.pending.toArray),
      ("support",supportJson learner.master frozen.active frozen.weights)]
    return replaceContext learner frozen
  let before := replayFast learner.master prepared.active prepared.cache samples context.id context.history
  let p := prediction learner.master prepared.cache samples
  require "cache preparation changed support" (prepared.active == context.active)
  let stepper := fastStep p resolveEvent (prior prepared.active)
  let outcome := ingestUsing stepper (fastStep_eq p resolveEvent (prior prepared.active)) before (asEvent context.id raw)
  let reference := replayFast learner.master prepared.active prepared.cache samples context.id all
  require "fixed support incremental/replay disagreement" (outcome.state == reference)
  let beforeWeights := fastBelief p resolveEvent (prior prepared.active) before.evidence
  require "new unconsumed input changed old belief" (beforeWeights == context.weights)
  let next : Context := {prepared with history := all}
  let next := assignView learner.master next samples outcome.state
  emit "event" [("world",toJson raw.world),("context_id",toJson context.id),("event_id",toJson raw.eventId),
    ("raw",raw.original),("payload_hash",toJson (asEvent context.id raw).payloadHash),
    ("hash_algorithm",toJson "Lean String hash64 diagnostic; full content authoritative"),
    ("previous_support",supportJson learner.master context.active beforeWeights),
    ("support",supportJson learner.master next.active next.weights),("total",toJson next.weights.sum),
    ("status",toJson (statusText outcome.status)),("accepted_ids",toJson next.accepted),
    ("pending",.arr next.pending.toArray),("full_history_feasible",toJson next.feasible),
    ("incremental_equals_replay",toJson true),
    ("program_evaluations",toJson next.evaluations),("ast_node_visits",toJson next.astVisits),
    ("cache_hits",toJson next.cacheHits),("evaluation_limit",toJson learner.evaluationLimit),
    ("probability_scope",toJson "conditional active support; accepted subset if full_history_feasible=false")]
  let (learner,next) ← if freshCanonical && !next.feasible then expandContext learner next else pure (learner,next)
  learnLibrary (replaceContext learner next)

def query (learner : Learner) (j : Json) : IO Learner := do
  let world ← checked ((← checked (j.getObjVal? "world")).getStr?)
  let input ← checked (readBits (← checked ((← checked (j.getObjVal? "input")).getStr?)))
  let mask ← checked (optionalText j "mask" (bitsText (List.replicate input.length true)))
  let visible ← checked (readBits mask)
  let action ← checked (optionalNat j "action")
  let eventId ← checked (optionalNat j "event_id")
  require "invalid query signal length or mask" (input.length ≤ 8192 && visible.length == input.length)
  require "invalid query action" (action ≤ 1)
  let (learner,context) ← getContext learner world
  let positive := context.active.filter (fun id => 0 < context.weights[id]?.getD 0)
  if context.cutoff || context.evaluations+positive.length > learner.evaluationLimit then
    emit "prediction_unavailable" [("world",toJson world),("raw",j),("reason",toJson "evaluation_budget_cutoff")]
    return learner
  let mut distribution : List (String × Nat) := []
  let mut charged := context
  for id in context.active do
    let mass := context.weights[id]?.getD 0
    if 0 < mass then
      if let some program := learner.master[id]? then
        let output := bitsText (eval program input)
        charged := {charged with evaluations := charged.evaluations+1, astVisits := charged.astVisits+nodes program}
        let old := (distribution.find? (fun (value,_) => value == output)).map Prod.snd |>.getD 0
        distribution := (distribution.filter (fun (value,_) => value != output)) ++ [(output,old+mass)]
  emit "prediction" [("world",toJson world),("context_id",toJson context.id),
    ("event_id",toJson eventId),("input",toJson (bitsText input)),
    ("mask",toJson mask),("action",toJson action),("raw",j),
    ("support",supportJson learner.master context.active context.weights),
    ("distribution",.arr ((distribution.map (fun (output,mass) => Json.mkObj
      [("output",toJson output),("mass",toJson mass)])).toArray)),
    ("total",toJson context.weights.sum),("full_history_feasible",toJson context.feasible),
    ("program_evaluations",toJson charged.evaluations),("ast_node_visits",toJson charged.astVisits),
    ("probability_scope",toJson "predictive distribution conditional on current declared support/accepted evidence")]
  return replaceContext learner charged

def searchJson (search : SearchState) : Json :=
  let programs (ps : List (Bounded.Candidate search.basis (limits search.cap))) : Json :=
    .arr ((ps.map (fun c => treeJson c.program)).toArray)
  let cursor := match search.machine.cursor with
    | .seeds remaining => Json.mkObj [("kind",toJson "seeds"),
        ("remaining",.arr ((remaining.map (fun p => treeJson p.val)).toArray))]
    | .pairs base left right => Json.mkObj [("kind",toJson "pairs"),
        ("base",programs base.candidates),("left",programs left),("right",programs right)]
  Json.mkObj [("basis",.arr ((search.basis.map treeJson).toArray)),("cap",toJson search.cap),
    ("used",toJson search.used),("generated",toJson search.machine.generated),
    ("pool",programs search.machine.pool.candidates),("cursor",cursor)]

def stateJson (learner : Learner) : Json := Json.mkObj
  [("mode",toJson learner.mode),("global_work",toJson learner.globalWork),
   ("work_per_event",toJson learner.workPerEvent),("work_limit",toJson learner.workLimit),
   ("max_active",toJson learner.maxActive),("evaluation_limit",toJson learner.evaluationLimit),
   ("master",.arr ((learner.master.map treeJson).toArray)),
   ("library",.arr ((learner.library.map treeJson).toArray)),
   ("dictionary",graphJson learner.dictionary learner.roots),
   ("contexts",.arr ((learner.contexts.map (fun c => Json.mkObj
     [("world",toJson c.world),("context_id",toJson c.id),("active",toJson c.active),("weights",toJson c.weights),
      ("accepted_ids",toJson c.accepted),("pending",.arr c.pending.toArray),
      ("work",toJson c.search.used),("operations",toJson c.operations),
      ("search",searchJson c.search),("cache",toJson c.cache),("cache_hits",toJson c.cacheHits),
      ("cutoff",toJson c.cutoff),("feasible",toJson c.feasible),
      ("family",.arr ((c.family.map treeJson).toArray)),
      ("program_evaluations",toJson c.evaluations),("ast_node_visits",toJson c.astVisits),
      ("raw_events",.arr ((c.history.map Raw.original).toArray))])).toArray))]

def handle (learner : Learner) (j : Json) : IO Learner := do
  match (← checked (optionalText j "command" "observe")) with
  | "init" =>
    require "init allowed only before first context" learner.contexts.isEmpty
    let mode ← checked (optionalText j "mode" "PERSISTENT")
    require "unknown comparison mode" (mode == "PERSISTENT" || mode == "RESET" || mode == "IRRELEVANT")
    let perEvent ← checked (optionalNat j "work_per_event" 256)
    let total ← checked (optionalNat j "work_limit" 2048)
    let cap ← checked (optionalNat j "max_active" 128)
    let evaluationCap ← checked (optionalNat j "evaluation_limit" 20000)
    require "technical budget cap" (perEvent ≤ 4096 && total ≤ 65536 && 6 ≤ cap && cap ≤ 1024)
    require "technical evaluation cap" (evaluationCap ≤ 65536)
    let library := if mode == "IRRELEVANT" then irrelevantSeeds else []
    let (nodes,roots) := compileMany library
    let next := {learner with
      mode := mode
      workPerEvent := perEvent
      workLimit := total
      maxActive := cap
      evaluationLimit := evaluationCap
      library := library
      dictionary := nodes
      roots := roots
      journal := learner.journal ++ [j]}
    emit "configured" [("mode",toJson mode),("work_per_event",toJson perEvent),
      ("work_limit",toJson total),("max_active",toJson cap),
      ("evaluation_limit",toJson evaluationCap),
      ("known_sources",toJson ([11,12] : List Nat)),("library",.arr ((library.map treeJson).toArray))]
    return next
  | "predict" =>
    let result ← query learner j
    return {result with journal := learner.journal ++ [j]}
  | "snapshot" =>
    let state := stateJson learner
    emit "snapshot" [("commands",.arr learner.journal.toArray),("state",state),
      ("state_signature",toJson (toString (hash state.compress))),
      ("hash_scope",toJson "diagnostic; replay compared using complete JSON state")]
    return learner
  | "expand" =>
    let world ← checked ((← checked (j.getObjVal? "world")).getStr?)
    let candidates ← checked ((← checked (j.getObjVal? "ids")).getArr?)
    let (learner,context) ← getContext learner world
    let valid := candidates.all (fun x => match x.getNat? with
      | .ok n => n < learner.master.length | .error _ => false)
    -- External callers cannot choose new priors or inject model support. Only the
    -- internal bounded proposer may declare an expansion after checks and replay.
    let next := {context with operations := context.operations ++ ["invalid_or_external_support_expansion"]}
    emit "invalid_expansion" [("world",toJson context.world),("requested_ids_in_master",toJson valid),
      ("rejected",toJson true),("belief_unchanged",toJson true),("external_events_added",toJson (0 : Nat))]
    return {replaceContext learner next with journal := learner.journal ++ [j]}
  | "observe" =>
    let recorded := {learner with journal := learner.journal ++ [j]}
    match parseRaw j with
    | .error reason =>
      emit "rejected_input" [("raw",j),("reason",toJson reason),("retained_in_journal",toJson true)]
      return recorded
    | .ok raw => observe recorded raw
  | _ =>
    emit "rejected_command" [("raw",j),("reason",toJson "unknown command"),("retained_in_journal",toJson true)]
    return {learner with journal := learner.journal ++ [j]}

def handleChecked (learner : Learner) (j : Json) : IO Learner := do
  try handle learner j
  catch error =>
    emit "rejected_input" [("raw",j),("reason",toJson error.toString),
      ("retained_in_journal",toJson true),("state_preserved",toJson true)]
    return {learner with journal := learner.journal ++ [j]}

def initial : IO Learner := do
  let generated := Bounded.generate primitives (limits 1024) 2000000
  let master := dedup ((generated.machine.pool.candidates.map Bounded.Candidate.program) ++ irrelevantSeeds)
  require "master enumeration did not finish" (generated.reason == .saturated)
  require "master omitted a declared initial atom" (primitives.all (fun p => p ∈ master))
  emit "master" [("universe",.arr (((master.zipIdx).map (fun (p,id) => Json.mkObj
    [("id",toJson id),("expr",treeJson p),("prior",toJson (1 : Nat))])).toArray)),
    ("master_work",toJson generated.ticks),("master_proposals",toJson generated.machine.generated),
    ("master_stop",toJson (reprStr generated.reason)),
    ("prior_scope",toJson "uniform finite master declared before input; active views explicitly conditional"),
    ("grammar",toJson "unchanged Expr; generated atoms identity/invert/rotate1..4 depth2 nodes5 proxyCost20; two declared length-invalid negative-control composites")]
  return {master := master}

def run : IO Unit := do
  let stdin ← IO.getStdin
  let mut learner ← initial
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.trimAscii.toString.isEmpty then continue
    match Json.parse line with
    | .error reason => emit "invalid_json" [("raw_line",toJson line),("reason",toJson reason)]
    | .ok j =>
      if (match optionalText j "command" "observe" with | .ok "restore" => true | _ => false) then
        try
          let saved ← checked (j.getObjVal? "snapshot")
          let commands ← checked ((← checked (saved.getObjVal? "commands")).getArr?)
          let expected ← checked (saved.getObjVal? "state")
          require "stale or different snapshot journal; continuous history preserved"
            (learner.journal.isEmpty || learner.journal.toArray == commands)
          let started ← IO.monoMsNow
          traceEnabled.set false
          let restored ← try
            let mut candidate ← initial
            for command in commands do candidate ← handleChecked candidate command
            pure candidate
          finally traceEnabled.set true
          let elapsed := (← IO.monoMsNow)-started
          let state := stateJson restored
          let same := expected == state
          emit "restored" [("state",state),("state_signature",toJson (toString (hash state.compress))),
            ("complete_state_equal",toJson same),("accepted",toJson same),
            ("external_events_added",toJson (0 : Nat)),("replay_wall_ms",toJson elapsed),
            ("replay_program_evaluations",toJson ((restored.contexts.map Context.evaluations).sum)),
            ("replay_search_work",toJson restored.globalWork),("replayed_commands",toJson commands.size)]
          if same then learner := restored
          else learner := {learner with journal := learner.journal ++ [j]}
        catch error =>
          traceEnabled.set true
          emit "restore_rejected" [("raw",j),("reason",toJson error.toString),
            ("state_preserved",toJson true),("external_events_added",toJson (0 : Nat))]
          learner := {learner with journal := learner.journal ++ [j]}
      else learner ← handleChecked learner j

end Father.Continuous

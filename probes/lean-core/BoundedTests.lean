import Father.Search.Bounded

open Father Father.Language Father.Composition Father.Bounded

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"PASS {name}" else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  let limits : Limits := ⟨2, 7, 256, 500⟩
  let zero := Bounded.generate (Search.primitiveCandidates 64) limits 0
  check "zero work cap creates no program" (zero.ticks == 0 && zero.machine.pool.candidates.isEmpty)
  let capped := Bounded.generate (Search.primitiveCandidates 64) limits 512
  check "depth 2 stops within 512 ticks without materializing trees" (capped.ticks ≤ 512)
  check "accepted pool is bounded" (capped.machine.pool.candidates.length ≤ 500)
  check "resource stop is distinct from exhaustion" (capped.reason != .saturated)
  let programs := capped.machine.pool.candidates.map Candidate.program
  check "depth 2 outputs obey all budgets" (programs.all
    (fun p => nodes p ≤ 7 && depth p ≤ 2 && codeLength p ≤ 256))
  check "accepted expressions are syntactically unique" (programs.eraseDups.length == programs.length)
  let smallLimits : Limits := ⟨1, 3, 20, 100⟩
  let small := Bounded.generate [.identity, .invert] smallLimits 200
  let expected := Composition.generate [.identity, .invert] smallLimits
  let actual := small.machine.pool.candidates.map Candidate.program
  check "small finite search saturates" (small.reason == .saturated)
  check "small complete space agrees with baseline enumeration"
    (actual.length == expected.length && actual.all (fun p => p ∈ expected))
  let dup := Bounded.generate [.invert, .invert] smallLimits 100
  check "duplicate seeds cannot add prior representations" (dup.machine.pool.candidates.length == 2)
  IO.println s!"RESOURCE depth=2 work_ticks={capped.ticks} generated={capped.machine.generated} accepted={programs.length} reason={repr capped.reason} ast_nodes={programs.foldl (fun n p => n + nodes p) 0}"
  IO.println "ALL 9 BOUNDED TESTS PASSED"

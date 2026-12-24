import Father.Experiment.Reuse

open Father Father.Language Father.Composition Father.Reuse Father.DAG Father.DAGJson

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"PASS {name}" else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  let fragment := Expr.seq (.rotate 1) (.xorMask [true,false,true,false])
  let a := Expr.seq fragment .invert
  let b := Expr.seq fragment (.rotate 2)
  let c := Expr.seq fragment (.rotate 3)
  check "composite fragment extracted from distinct task programs"
    (commonFragments [[a],[b]] == [fragment])
  check "one context cannot establish cross-context reuse" (commonFragments [[a]] == [])
  check "unexplained context produces no library" (commonFragments [[a],[]] == [])
  check "unrelated fragments produce no shared composite"
    (commonFragments [[.seq .invert (.rotate 1)],[.seq (.rotate 2) .identity]] == [])
  check "representation combinations are counted before materialization"
    (combinationCount [List.replicate 100 a,List.replicate 100 b] == 10000 &&
      bestShared 4096 [List.replicate 100 a,List.replicate 100 b] == [])
  let (oldNodes,oldRoots) := compileMany [a,b]
  let (newNodes,root) := compile oldNodes c
  check "new context preserves previous definitions and root identities"
    (oldNodes.isPrefixOf newNodes && oldRoots.all (fun r => r < oldNodes.length))
  check "the same nonprimitive node is reached by all three roots"
    ((sharedCompositeNodes newNodes (oldRoots ++ [root])).any (fun shared =>
      (oldRoots ++ [root]).all (fun r => shared ∈ reachable newNodes r)))
  check "every root is certified to expand to its original program"
    (([a,b,c].zip (oldRoots ++ [root])).all (fun (p,r) => (certify newNodes r p).isSome))
  check "references and dictionary have nonzero measured cost"
    (references newNodes (oldRoots ++ [root]) > 0 && bytes (graphJson newNodes (oldRoots ++ [root])) > 0)
  let p := Expr.seq .invert (.rotate 7)
  let q := Expr.seq (.rotate 7) .invert
  check "known semantic twins remain distinct syntax"
    (p != q && SemanticIdentity.knownRepresentative p == SemanticIdentity.knownRepresentative q)
  check "known class mass counts both explicit program masses"
    (SemanticIdentity.classMass p [(p,2),(q,3),(.identity,7)] == 5)
  check "finite observational agreement alone does not collapse unknown programs"
    (SemanticIdentity.knownRepresentative (.seq .invert .invert) != SemanticIdentity.knownRepresentative .identity)
  check "controlled unexplained output is not fitted by a forced candidate"
    ((minimumDescriptions [.identity,.invert] [⟨[true,false],[true]⟩]).isEmpty)
  let pred := fun h : Fin 2 => fun key : Fin 2 => [h.val == key.val]
  let table := ReuseExperiment.buildCache pred
  check "cached prediction table preserves actual outputs"
    ((List.finRange 2).all (fun h => (List.finRange 2).all (fun key =>
      ReuseExperiment.cached table h key == pred h key)))
  let p3 := fun h : Fin 3 => fun key : Fin 2 => [h.val % 2 == key.val]
  let resolve := fun source : Nat => if source == 0 then some (0 : Fin 2)
    else if source == 1 then some 1 else none
  let compact := TraceTable.model p3 resolve (fun _ => 1)
  let original := FiniteReplay.model p3 resolve (fun _ => 1)
  let cases : List (List (Evidence.Record 2)) := [[],[⟨0,1,⟨0,[true]⟩,true⟩],
    [⟨0,1,⟨0,[true]⟩,false⟩],[⟨0,1,⟨0,[]⟩,true⟩],
    [⟨1,2,⟨1,[false]⟩,true⟩,⟨0,1,⟨0,[true]⟩,true⟩]]
  let inputs : List Evidence.Input := [.external 3 ⟨0,[true]⟩,.external 4 ⟨1,[]⟩,
    .external 5 ⟨99,[]⟩,.derived (.external 0) []]
  check "coalesced outcome rows preserve masses and actual step branches"
    (compact.rows.length == 2 && original.rows.length == 3 && cases.all (fun records =>
      let a : Evidence.State compact := ⟨records,[]⟩
      let b : Evidence.State original := ⟨records,[]⟩
      Evidence.belief a == Evidence.belief b && inputs.all (fun input =>
        let na := Evidence.step a input
        let nb := Evidence.step b input
        na.status == nb.status && na.state.records == nb.state.records &&
          na.state.pending == nb.state.pending && Evidence.belief na.state == Evidence.belief nb.state)))
  IO.println "ALL 15 REUSE TESTS PASSED"

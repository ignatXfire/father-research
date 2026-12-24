import Father.Language.DAGJson
import Father.Search.Bounded

open Father Father.Language Father.DAG Father.DAGJson

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"PASS {name}" else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  check "self-cycle rejected before execution" (validate [.seq 0 0]).isNone
  check "forward reference rejected" (validate [.atom .identity,.seq 0 2]).isNone
  check "unknown reference rejected" (validate [.atom .invert,.seq 0 99]).isNone
  check "wrong expected expansion rejected" (certify [.atom .identity] 0 .invert).isNone
  check "unknown root rejected" (certify [.atom .identity] 1 .identity).isNone
  let programs := (Bounded.generate [.identity,.invert,.rotate 1,.xorMask [true,false]]
    ⟨2,5,30,1000⟩ 100000).machine.pool.candidates.map Bounded.Candidate.program
  check "tree codec round-trip all generated test programs" (programs.all
    (fun p => (decodeTree 1000 (treeJson p)).toOption == some p))
  let (nodes,roots) := compileMany programs
  check "graph codec round-trip including dictionary and roots"
    ((decodeGraph (graphJson nodes roots)).toOption == some (nodes,roots))
  check "hash cons creates no duplicate raw definitions" (nodes.eraseDups.length == nodes.length)
  check "compiler output certifies against every original expression" ((programs.zip roots).all
    (fun (p,r) => (certify nodes r p).isSome))
  let probes := [[],[true],[false,true,false],[true,false,true,true,false,false,false]]
  check "direct DAG evaluation equals tree on every codec fixture" ((programs.zip roots).all
    (fun (p,r) => match certify nodes r p with
      | none => false
      | some certificate => probes.all (fun input =>
          evaluate certificate.packed.graph certificate.root input == eval p input)))
  check "bad bit string rejected" ((decodeTree 1000 (arr [number 3,Lean.toJson "12"])).toOption.isNone)
  check "decoder rejects malformed cyclic graph" ((decodeGraph (graphJson [.seq 0 0] [0])).toOption.isNone)
  IO.println s!"CODEC_DOMAIN programs={programs.length} nodes={nodes.length} roots={roots.length} tree_bytes={bytes (forestJson programs)} dag_bytes={bytes (graphJson nodes roots)}"
  IO.println "ALL 12 DAG TESTS PASSED"

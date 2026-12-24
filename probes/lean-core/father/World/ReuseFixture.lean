import Father.Search.Enumerate
import Lean.Data.Json

namespace Father.ReuseFixture
open Language Search Lean

def step64 (state : UInt64) : UInt64 :=
  let state := state ^^^ (state <<< 13)
  let state := state ^^^ (state >>> 7)
  state ^^^ (state <<< 17)

def stream : Nat → UInt64 → BitSeq
  | 0, _ => []
  | count+1, state =>
      let next := step64 state
      (next &&& 1 == 1) :: stream count next

def maskA : BitSeq := stream 128 0xA11CE
def maskB : BitSeq := stream 128 0xB0B

/-- All atoms and resource limits are declared before task data are inspected. -/
def atoms : List Expr := [.identity,.invert,.rotate 1,.rotate 2,.rotate 3,.rotate 4,
  .xorMask maskA,.xorMask maskB]

private def shared : Expr := .seq (.rotate 3) (.xorMask maskA)
private def rule : Nat → Expr
  | 0 => .seq shared (.rotate 1)
  | 1 => .seq shared .invert
  | _ => .seq shared (.rotate 4)

private def unrelatedRule : Nat → Expr
  | 0 => .seq (.rotate 1) (.xorMask maskA)
  | 1 => .seq (.rotate 2) (.xorMask maskB)
  | _ => .seq .invert (.rotate 4)

inductive Split where
  | training | validation | holdout
  deriving Repr, BEq, DecidableEq

def dimensions : Split → List (Nat × Nat)
  | .training => [(11,64),(29,128)]
  | .validation => [(43,96)]
  | .holdout => [(71,256),(97,1024)]

def samples (context : Nat) (split : Split) (unrelated : Bool := false) : List Transition :=
  (dimensions split).map (fun (seed,length) =>
    let input := stream length (UInt64.ofNat (seed + 1009 * (context+1)))
    ⟨input, eval (if unrelated then unrelatedRule context else rule context) input⟩)

def corrupt : List Transition → List Transition
  | [] => []
  | first :: rest =>
      let after := match first.after with | [] => [true] | x :: xs => (!x) :: xs
      { first with after := after } :: rest

def textBits (bits : BitSeq) : String :=
  String.ofList (bits.map (fun b => if b then '1' else '0'))

def splitName : Split → String
  | .training => "training"
  | .validation => "validation"
  | .holdout => "holdout"

def emitFixture : IO Unit := do
  IO.println ((Json.mkObj [("kind",toJson "fixture_contract"),
    ("generator",toJson "UInt64 xorshift 13,7,17; nonzero declared seeds; no iid claim"),
    ("seed_formula",toJson "seed + 1009*(context+1)"),
    ("grammar",toJson "8 declared atoms; seq; depth<=2; nodes<=5; proxyCost<=150"),
    ("work_cap",toJson (2000000 : Nat)),("accepted_cap",toJson (2000 : Nat)),
    ("sharing_selection",toJson "minimum actual UTF8 JSON bytes; no probabilistic reweighting"),
    ("memoization",toJson false)]).compress)
  for unrelated in [false,true] do
    for context in [0,1,2] do
      for split in [Split.training,.validation,.holdout] do
        for (sample,index) in (samples context split unrelated).zipIdx do
          IO.println ((Json.mkObj [("kind",toJson "frozen_sample"),
            ("unrelated",toJson unrelated),("context",toJson context),
            ("split",toJson (splitName split)),("index",toJson index),
            ("input",toJson (textBits sample.before)),("output",toJson (textBits sample.after))]).compress)

end Father.ReuseFixture

import Father.Core.Types

namespace Father

/-- Provenance is explicit. Internal conclusions may point to prior information,
but they do not magically become new external evidence. -/
inductive Provenance where
  | external (source : SourceId)
  | derived (parents : List Provenance)
  deriving Repr, BEq

namespace Provenance

def roots : Provenance → List SourceId
  | .external source => [source]
  | .derived parents => parents.flatMap roots

@[simp] theorem roots_external (source : SourceId) :
    roots (.external source) = [source] := by
  exact roots.eq_1 source

@[simp] theorem roots_derived (parents : List Provenance) :
    roots (.derived parents) = parents.flatMap roots := by
  exact roots.eq_2 parents

end Provenance

/-- The trusted ledger records which external source tokens were already consumed.
It prevents the SAME external datum from being accepted twice as fresh evidence. -/
structure EvidenceLedger where
  consumed : List SourceId
  deriving Repr, BEq, DecidableEq

namespace EvidenceLedger

def empty : EvidenceLedger := ⟨[]⟩

def accept (ledger : EvidenceLedger) (source : SourceId) : Option EvidenceLedger :=
  if source ∈ ledger.consumed then
    none
  else
    some ⟨source :: ledger.consumed⟩

@[simp] theorem accept_seen_is_none
    (ledger : EvidenceLedger) (source : SourceId)
    (h : source ∈ ledger.consumed) :
    ledger.accept source = none := by
  simp [accept, h]

@[simp] theorem accept_fresh_is_some
    (ledger : EvidenceLedger) (source : SourceId)
    (h : source ∉ ledger.consumed) :
    ledger.accept source = some ⟨source :: ledger.consumed⟩ := by
  simp [accept, h]

end EvidenceLedger

end Father

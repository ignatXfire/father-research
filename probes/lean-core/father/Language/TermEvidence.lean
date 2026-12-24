import Father.Language.TermCode
import Father.Core.EvidenceUpdate

namespace Father.Lambda

/-- A typed future Core interface for computation records. It provides NO prior
or world likelihood for terms. Parent authority is supplied explicitly. -/
def internalReceipt (parents : Provenance) (result : Term) : Evidence.Input :=
  .derived parents (encode result)

theorem internal_receipt_not_external (parents : Provenance) (result : Term)
    (delivery : Nat) (observation : ExternalObservation) :
    internalReceipt parents result ≠ Evidence.Input.external delivery observation := by
  simp [internalReceipt]

theorem internal_preserves_mass {model : Evidence.Model n k} (state : Evidence.State model)
    (parents : Provenance) (result : Term) (h : Fin n) :
    Evidence.mass (Evidence.step state (internalReceipt parents result)).state h = Evidence.mass state h :=
  Evidence.derived_no_amplification state parents (encode result) h

theorem internal_preserves_records {model : Evidence.Model n k} (state : Evidence.State model)
    (parents : Provenance) (result : Term) :
    (Evidence.step state (internalReceipt parents result)).state.records = state.records := rfl

end Father.Lambda

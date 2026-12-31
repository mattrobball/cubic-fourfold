module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.Defs
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUp.Composite

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The last stage of a succession of blow-ups of an integral locally noetherian scheme is
integral once it is nonempty. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral"]
theorem isIntegral_blowUpSequence_last (Y : Scheme) (T : Y.BlowUpSequence) :
    IsIntegral Y → IsLocallyNoetherian Y → Nonempty T.last → IsIntegral T.last := by
  induction T with
  | nil Y =>
      intro hIntegral _ _
      exact hIntegral
  | cons Y D rest ih =>
      intro hIntegral hNoetherian hNonempty
      have hBlowUp : Nonempty D.blowUp := hNonempty.map rest.composite.base
      have hD : D.support ≠ ⊤ := by
        intro hTop
        have hZero : D = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.mp hTop
        subst D
        exact (Scheme.IdealSheafData.blowUp.isEmpty_bot).false hBlowUp.some
      have hStep : IsIntegral D.blowUp :=
        Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
          (Scheme.BlowUpSequence.cons Y D (Scheme.BlowUpSequence.nil D.blowUp))
          (fun i => by
            have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
            subst i
            exact hD)
      exact ih hStep (Scheme.IdealSheafData.blowUp.isLocallyNoetherian D) hNonempty

end HodgeAtoms

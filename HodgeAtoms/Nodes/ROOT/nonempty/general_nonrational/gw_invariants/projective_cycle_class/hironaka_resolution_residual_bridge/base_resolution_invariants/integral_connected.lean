module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Hironaka.Scheme.BlowUp.Composite
public import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.integral_connected"]
theorem hironakaResolutionLastIntegralConnected
    (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.IsIntegral S.last ∧ ConnectedSpace ↥S.last := by
  open AlgebraicGeometry AlgebraicGeometry.Scheme in
  obtain ⟨U, hU, hIso⟩ := hS.exists_dense_isIso
  obtain ⟨u, hu⟩ := hU.nonempty
  let e := @asIso _ _ _ _ (S.composite ∣_ U) hIso
  have hLast : Nonempty S.last := ⟨(e.inv ⟨u, hu⟩).1⟩
  have hPreserve : ∀ (Y : Scheme) (T : Y.BlowUpSequence),
      IsIntegral Y → IsLocallyNoetherian Y → Nonempty T.last → IsIntegral T.last := by
    intro Y T
    induction T with
    | nil Y =>
        intro hIntegral hNoetherian hNonempty
        exact hIntegral
    | cons Y D rest ih =>
        intro hIntegral hNoetherian hNonempty
        have hBlowUp : Nonempty D.blowUp :=
          hNonempty.map rest.composite.base
        have hD : D.support ≠ ⊤ := by
          intro hTop
          have hZero : D = ⊥ := IdealSheafData.support_eq_top_iff.mp hTop
          subst D
          exact (IdealSheafData.blowUp.isEmpty_bot).false hBlowUp.some
        have hStep : IsIntegral D.blowUp :=
          Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
            (BlowUpSequence.cons Y D (BlowUpSequence.nil D.blowUp))
            (fun i => by
              have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
              subst i
              exact hD)
        exact ih hStep (IdealSheafData.blowUp.isLocallyNoetherian D) hNonempty
  let : FiniteType X.hom := X.prop.1
  have hNoetherian : IsLocallyNoetherian X.left := X.hom.isLocallyNoetherian_of_field
  have hIntegral : IsIntegral S.last := hPreserve X.left S inferInstance hNoetherian hLast
  let : IsIntegral S.last := hIntegral
  exact ⟨hIntegral, inferInstance⟩

end HodgeAtoms

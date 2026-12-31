module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The exceptional locus needed in the fibre unit criterion is either empty
or the closed point of the forgotten section. -/
theorem extraMark_isIso_off_finite
    {K : Type u} [Field K] {m n : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) m}
    {Q : PointedPrestableFamily (Spec (.of K)) n}
    {r : P.total ⟶ Q.total} {δ : Spec (.of K) ⟶ Q.total}
    {forgotten : Fin m} {remaining : Fin n → Fin m}
    {extra : Set P.total → {Z : Scheme.{u}} → (Z ⟶ P.total) → Set P.total → Prop}
    (h : ExtraMarkGeometricFiberDescription P Q r δ forgotten remaining extra) :
    ∃ (Z : Set Q.total) (hZ : IsClosed Z),
      let U : Q.total.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
      Z.Finite ∧ IsIso (pullback.snd r U.ι) := by
  let k := IsLocalRing.closedPoint K
  let p := δ k
  by_cases he : p ∉ Q.toBase.smoothLocus ∨ ∃ i : Fin n, Q.marking i k = p
  · obtain ⟨_, _, hp, hx⟩ := h.exceptional he
    exact ⟨{p}, hp, Set.finite_singleton p, hx.2.2.2.1⟩
  · have hi := h.isIso_of_smooth_unmarked
      ⟨Classical.byContradiction fun hn => he (.inl hn), fun hm => he (.inr hm)⟩
    refine ⟨∅, isClosed_empty, Set.finite_empty, ?_⟩
    exact (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso hi

end HodgeAtoms.Stack

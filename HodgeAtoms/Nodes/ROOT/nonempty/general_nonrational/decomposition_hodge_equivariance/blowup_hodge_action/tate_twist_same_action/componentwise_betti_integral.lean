module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_internal
public import TauCeti.Algebra.DirectSum.FiniteSupport
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- On an integral smooth projective scheme `X` over `Spec ℂ`, the componentwise Hodge pieces
agree with the canonical Betti–de Rham Hodge pieces. -/
@[blueprint "componentwise_betti_integral"]
theorem componentwiseBettiIntegral (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (pq : ℤ × ℤ) :
    componentwiseBettiHodgePiece X pq
      = (canonicalRationalHodgeStructure X).piece pq := by
  classical
  haveI : Module.Finite ℚ
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) :=
    componentwiseBettiFiniteDimensional X
  have hV : Module.Finite ℂ
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) :=
    Module.Finite.base_change ℚ ℂ _
  have hAint : DirectSum.IsInternal (componentwiseBettiHodgePiece X) :=
    componentwiseBettiInternal X
  have hBint : DirectSum.IsInternal
      (fun pq : ℤ × ℤ => (canonicalRationalHodgeStructure X).piece pq) :=
    (canonicalRationalHodgeStructure X).isInternal
  have hBfin : {pq : ℤ × ℤ | (canonicalRationalHodgeStructure X).piece pq ≠ ⊥}.Finite :=
    (canonicalRationalHodgeStructure X).finite_support
  have hAin : iSupIndep (componentwiseBettiHodgePiece X) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hAint).1
  haveI : Fintype {pq : ℤ × ℤ // componentwiseBettiHodgePiece X pq ≠ ⊥} :=
    hAin.fintypeNeBotOfFiniteDimensional
  have hAfin : {pq : ℤ × ℤ | componentwiseBettiHodgePiece X pq ≠ ⊥}.Finite :=
    Set.finite_coe_iff.mpr (Finite.of_fintype _)
  have hφ : ((DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (𝟙 X))))).baseChange ℂ)
      = LinearMap.id := by
    have hcid : TopCat.ofHom (Point.continuousMap (𝟙 X))
        = 𝟙 (TopCat.of (ComplexPoint X)) := by
      have h1 : Point.continuousMap (𝟙 X) = ContinuousMap.id (ComplexPoint X) :=
        ContinuousMap.ext_iff.mpr (congrFun rfl)
      rw [h1]
      exact TopCat.ofHom_id
    simp [hcid, AlgebraicTopology.Singular.cohomologyMap_id, DirectSum.lmap_id,
      LinearMap.baseChange_id]
  have hle : ∀ pq : ℤ × ℤ, componentwiseBettiHodgePiece X pq
      ≤ (canonicalRationalHodgeStructure X).piece pq := by
    intro pq t ht
    unfold componentwiseBettiHodgePiece at ht
    simp only [Submodule.mem_iInf] at ht
    have hmem := ht X (𝟙 X) (IsOpenImmersion.of_isIso (𝟙 X.left))
      (IsClosedImmersion.instOfIsIsoScheme (𝟙 X.left))
      (inferInstance : AlgebraicGeometry.IsIntegral X.left) (inferInstance : Smooth X.hom)
      (inferInstance : IsProjective X.hom)
    simpa [hφ] using hmem
  set s := (hAfin.union hBfin).toFinset with hs_def
  have hsubA : ∀ pq ∉ s, Subsingleton ↥(componentwiseBettiHodgePiece X pq) := by
    intro pq hpq
    have hbot : componentwiseBettiHodgePiece X pq = ⊥ := by
      by_contra hne
      have hmem : pq ∈ (hAfin.union hBfin).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact Or.inl hne
      exact hpq hmem
    rw [hbot]
    infer_instance
  have hsubB : ∀ pq ∉ s, Subsingleton ↥((canonicalRationalHodgeStructure X).piece pq) := by
    intro pq hpq
    have hbot : (canonicalRationalHodgeStructure X).piece pq = ⊥ := by
      by_contra hne
      have hmem : pq ∈ (hAfin.union hBfin).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact Or.inr hne
      exact hpq hmem
    rw [hbot]
    infer_instance
  have hrankA : Module.finrank ℂ
        (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))
      = ∑ pq ∈ s, Module.finrank ℂ ↥(componentwiseBettiHodgePiece X pq) := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (componentwiseBettiHodgePiece X)) hAint)]
    exact TauCeti.finrank_directSum_eq_sum _ s hsubA
  have hrankB : Module.finrank ℂ
        (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))
      = ∑ pq ∈ s, Module.finrank ℂ ↥((canonicalRationalHodgeStructure X).piece pq) := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun pq : ℤ × ℤ =>
        (canonicalRationalHodgeStructure X).piece pq)) hBint)]
    exact TauCeti.finrank_directSum_eq_sum _ s hsubB
  have hsumEq : ∑ pq ∈ s, Module.finrank ℂ ↥(componentwiseBettiHodgePiece X pq)
      = ∑ pq ∈ s, Module.finrank ℂ ↥((canonicalRationalHodgeStructure X).piece pq) :=
    hrankA.symm.trans hrankB
  have hterm : ∀ pq ∈ s, Module.finrank ℂ ↥(componentwiseBettiHodgePiece X pq)
      ≤ Module.finrank ℂ ↥((canonicalRationalHodgeStructure X).piece pq) :=
    fun pq _ => Submodule.finrank_mono (hle pq)
  have heq : ∀ pq ∈ s, Module.finrank ℂ ↥(componentwiseBettiHodgePiece X pq)
      = Module.finrank ℂ ↥((canonicalRationalHodgeStructure X).piece pq) :=
    (Finset.sum_eq_sum_iff_of_le hterm).mp hsumEq
  by_cases hpq : pq ∈ s
  · exact Submodule.eq_of_le_of_finrank_eq (hle pq) (heq pq hpq)
  · have hAbot : componentwiseBettiHodgePiece X pq = ⊥ := by
      by_contra hne
      have hmem : pq ∈ (hAfin.union hBfin).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact Or.inl hne
      exact hpq hmem
    have hBbot : (canonicalRationalHodgeStructure X).piece pq = ⊥ := by
      by_contra hne
      have hmem : pq ∈ (hAfin.union hBfin).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact Or.inr hne
      exact hpq hmem
    rw [hAbot, hBbot]

end HodgeAtoms.TwistInvariance

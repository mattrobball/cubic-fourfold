module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.cochain_total_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped DirectSum Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Under rational cochain comparison and Betti coefficient extension, each canonical bidegree
is exactly its geometric subspace in total complex cohomology with ordinary coefficients. -/
@[blueprint "unlifted_betti_canonical_hodge_pieces"]
theorem unliftedBettiCanonicalHodgePieces (Y : SmoothProjectiveComplexVariety) :
    let N := TopologicalSpace.dim Y.over.left
    let X := ComplexPoint Y.over
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.over.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.over.hom)
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1.trans eULC)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let comp : (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      (cochainTotalComparison TY).symm
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    ∀ p q : ℤ,
      (((canonicalRationalHodgeStructure Y.over).piece (p, q)).map compC.toLinearMap).map
        b.toLinearMap = hodge p q := by
  classical
  intro N X T HQ HC HQ_ulift HC_ulift H eULQ eULC b hodge TY comp compC
  letI : Smooth Y.over.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.over.hom)
  letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
  letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
  let H₀ := DirectSum ℕ fun k => (Cohomology ℚ T k : Type)
  let liftQ : H₀ ≃ₗ[ℚ] DirectSum ℕ HQ_ulift := DirectSum.congrLinearEquiv fun n =>
    (cochainModelComparison ℚ T n).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).symm.toLinearEquiv
  let F : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] DirectSum ℕ HC_ulift :=
    (liftQ.baseChange ℚ ℂ _ _).trans (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have hlift : liftQ = comp.trans eULQ.symm := by
    apply LinearEquiv.toLinearMap_injective
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    simp only [comp, cochainTotalComparison.eq_def]
    change DirectSum.lmap (fun k => ((cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv).toLinearMap)
        (DirectSum.lof ℚ ℕ _ n x) =
      DirectSum.lmap
        (fun k => (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm.toLinearMap)
        (DirectSum.lmap (fun k => (cochainModelComparison ℚ T k).toLinearEquiv.toLinearMap)
          (DirectSum.lof ℚ ℕ _ n x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof]
    exact (DirectSum.lmap_lof (R := ℚ) (fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm.toLinearMap)
      n ((cochainModelComparison ℚ T n).toLinearEquiv x)).symm
  have hF : compC.trans b = F.trans eULC := by
    apply LinearEquiv.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x =>
      dsimp only [LinearEquiv.trans_apply, compC, b, F, LinearEquiv.baseChange_tmul]
      rw [hlift]
      rfl
  have hplain (p q : ℕ) :
      ((hodgeComponentULift (E := Fin N → ℂ) X p q).map
          (DirectSum.lof ℂ ℕ HC_ulift (p + q))).map eULC.toLinearMap =
        ((deRhamClass (E := Fin N → ℂ) X).2 p q).map (DirectSum.lof ℂ ℕ HC (p + q)) := by
    let u := (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (p + q)).toLinearEquiv
    have hmem (x : HC_ulift (p + q)) :
        x ∈ hodgeComponentULift (E := Fin N → ℂ) X p q ↔
          u x ∈ (deRhamClass (E := Fin N → ℂ) X).2 p q := by
      dsimp only [u]
      rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
      exact mem_hodgeComponentULift_iff (E := Fin N → ℂ) X p q x
    have hu : (hodgeComponentULift (E := Fin N → ℂ) X p q).map u.toLinearMap =
        (deRhamClass (E := Fin N → ℂ) X).2 p q := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmem x).mp hx
      · intro hy
        exact ⟨u.symm y, (hmem _).mpr (by simpa using hy), u.apply_symm_apply y⟩
    have hmap : eULC.toLinearMap.comp (DirectSum.lof ℂ ℕ HC_ulift (p + q)) =
        (DirectSum.lof ℂ ℕ HC (p + q)).comp u.toLinearMap := by
      refine LinearMap.ext fun x => ?_
      exact DirectSum.lmap_lof (R := ℂ) (fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.toLinearMap) _ x
    exact (Submodule.map_comp _ _ _).symm.trans
      ((congrArg (fun L => (hodgeComponentULift (E := Fin N → ℂ) X p q).map L) hmap).trans
        ((Submodule.map_comp _ _ _).trans
          (congrArg (Submodule.map (DirectSum.lof ℂ ℕ HC (p + q))) hu)))
  intro p q
  have hcan := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).2.2.2.2 (p, q)
  have hpq :
      ((TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, q)).map
          F.toLinearMap =
        if 0 ≤ p ∧ 0 ≤ q then
          (hodgeComponentULift (E := Fin N → ℂ) X p.toNat q.toNat).map
            (DirectSum.lof ℂ ℕ HC_ulift (p.toNat + q.toNat))
        else ⊥ := hodgeWeightSpaces_pieces Y p q
  rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece, hcan] at hpq
  have hmove : (((canonicalRationalHodgeStructure Y.over).piece (p, q)).map
        compC.toLinearMap).map b.toLinearMap =
      (((canonicalRationalHodgeStructure Y.over).piece (p, q)).map F.toLinearMap).map
        eULC.toLinearMap :=
    (Submodule.map_comp _ _ _).symm.trans
      ((congrArg (fun L : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] DirectSum ℕ HC =>
          ((canonicalRationalHodgeStructure Y.over).piece (p, q)).map L.toLinearMap) hF).trans
        (Submodule.map_comp _ _ _))
  refine hmove.trans ?_
  rw [hpq]
  by_cases h : 0 ≤ p ∧ 0 ≤ q
  · simpa only [hodge, if_pos h] using hplain p.toNat q.toNat
  · simp only [hodge, if_neg h, Submodule.map_bot]

end HodgeAtoms

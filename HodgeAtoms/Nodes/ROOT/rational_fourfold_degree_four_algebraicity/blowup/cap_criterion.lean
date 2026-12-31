module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A smooth projective complex fourfold satisfies `FourfoldHodgeAlgebraic` if and only if the
complex-oriented rational cap product of every rational `(2, 2)` Hodge class in singular cohomology
lies in the image of the homological cycle class map `projectiveCycleClass X 2`. -/
theorem fourfoldHodgeAlgebraic_iff_cap
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom] [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom] [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] :
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    FourfoldHodgeAlgebraic X ↔
      ∀ x : Cohomology ℚ (TopCat.of (ComplexPoint X)) 4,
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) 4 x) ∈
          (canonicalRationalHodgeStructure X).piece (2, 2) →
        complexPointRationalCap X 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom x) ∈
          LinearMap.range (projectiveCycleClass X (2 : ℤ)) := by
  let : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let T := TopCat.of (ComplexPoint X)
  let eBetti := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
    (Classical.choose (betti_hc_cochain_comparison ℚ) T)).toLinearEquiv
  let e := (rationalCohomologyLinearEquivSingularCohomology X 4).trans eBetti.symm
  have heBetti_symm : ∀ y : Cohomology ℚ T 4,
      eBetti.symm y = (cochainModelComparison ℚ T 4).hom.hom y := by
    intro y
    apply eBetti.injective
    rw [eBetti.apply_symm_apply, chosenWitnessTransportDirect T 4]
    exact (ConcreteCategory.congr_hom (cochainModelComparison ℚ T 4).hom_inv_id y).symm
  have hCoh : ∀ b : TensorProduct ℤ ℚ (ChowGroup X.left (2 : ℤ)),
      projectiveCohomologicalClass X 4 (2 : ℤ) b =
        (smoothProjectivePoincareDuality X 4 2 (by decide)).toLinearMap
          (projectiveCycleClass X (2 : ℤ) b) := fun _ => rfl
  have hCap := smoothProjectivePoincareDuality_eq_cap X 4 2 (by decide)
  have hRange_iff : ∀ z, z ∈ LinearMap.range (projectiveCohomologicalClass X 4 (2 : ℤ)) ↔
      complexPointRationalCap X 4 2 (by decide) z ∈
        LinearMap.range (projectiveCycleClass X (2 : ℤ)) := by
    intro z
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rw [← hb, hCoh b, ← hCap]
      exact ((smoothProjectivePoincareDuality X 4 2 (by decide)).symm_apply_apply _).symm
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rw [hCoh b]
      have hb' : (smoothProjectivePoincareDuality X 4 2 (by decide)).symm z =
          projectiveCycleClass X (2 : ℤ) b := by
        change (smoothProjectivePoincareDuality X 4 2 (by decide)).symm.toLinearMap z = _
        rw [hCap]
        exact hb.symm
      rw [← hb']
      exact (smoothProjectivePoincareDuality X 4 2 (by decide)).apply_symm_apply z
  constructor
  · intro hAlg x hx
    unfold FourfoldHodgeAlgebraic at hAlg
    dsimp only at hAlg
    have hSheaf : (rationalCohomologyLinearEquivSingularCohomology X 4).symm x ∈
        hodgeClasses ℚ X 2 := by
      change _ ∈ (canonicalRationalHodgeStructure X).piece ((2 : ℕ), (2 : ℕ)) at hx
      rw [canonicalRationalHodgeStructure_piece_nat] at hx
      simp only [Submodule.mem_comap] at hx
      rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul] at hx
      obtain ⟨w, hw, hwx⟩ := hx
      have hwx' := DirectSum.of_injective 4 hwx
      rw [hwx'] at hw
      have hmem : ∀ {y : H^4(X; ℚ)},
          fieldToDeRhamCohomologyLinear ℚ X 4 y ∈ hodgePiece X 2 2 4 →
          y ∈ hodgeClasses ℚ X 2 := fun hy => hy
      exact hmem (by convert hw)
    have hMem : e ((rationalCohomologyLinearEquivSingularCohomology X 4).symm x) ∈
        LinearMap.range (projectiveCohomologicalClass X 4 (2 : ℤ)) :=
      hAlg (Submodule.mem_map_of_mem (f := e.toLinearMap) hSheaf)
    have hApply : (rationalCohomologyLinearEquivSingularCohomology X 4)
        ((rationalCohomologyLinearEquivSingularCohomology X 4).symm x) = x :=
      (rationalCohomologyLinearEquivSingularCohomology X 4).apply_symm_apply x
    have hMem' : eBetti.symm x ∈ LinearMap.range (projectiveCohomologicalClass X 4 (2 : ℤ)) := by
      change eBetti.symm ((rationalCohomologyLinearEquivSingularCohomology X 4)
        ((rationalCohomologyLinearEquivSingularCohomology X 4).symm x)) ∈ _ at hMem
      rw [hApply] at hMem
      exact hMem
    rw [heBetti_symm x] at hMem'
    exact (hRange_iff _).mp hMem'
  · intro hCapAlg
    unfold FourfoldHodgeAlgebraic
    dsimp only
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
    let x := rationalCohomologyLinearEquivSingularCohomology X 4 a
    have hx : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ T k : Type)) 4 x) ∈
        (canonicalRationalHodgeStructure X).piece (2, 2) := by
      change _ ∈ (canonicalRationalHodgeStructure X).piece ((2 : ℕ), (2 : ℕ))
      rw [canonicalRationalHodgeStructure_piece_nat]
      simp only [Submodule.mem_comap]
      rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul]
      refine ⟨fieldToDeRhamCohomologyLinear ℚ X 4 a, ha, ?_⟩
      congr 2
      exact ((rationalCohomologyLinearEquivSingularCohomology X 4).symm_apply_apply a).symm
    have hMem := hCapAlg x hx
    have hGoal : eBetti.symm x ∈ LinearMap.range (projectiveCohomologicalClass X 4 (2 : ℤ)) := by
      rw [heBetti_symm x]
      exact (hRange_iff _).mpr hMem
    exact hGoal

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.marked_incidence
import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open scoped MonObj Bicategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance high] SubMulAction.mulAction

set_option backward.isDefEq.respectTransparency false in
/-- A single compact incidence locus controls all finite Borel models of a numerical degree.
Over fixed target points its finite-stage supports detect actual ordinary maps. -/
theorem isCompact_borel_marked_image
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (d : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ) (i : Fin n) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∃ K : Set (ComplexPoint Y.over), IsCompact K ∧
      (∀ y ∈ K, ∃ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
        (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
        QuotientAddGroup.mk (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = d.val ∧
        markedMapMark n i F.toStableMap.obj = y) ∧
      ∀ s : ℕ, ∃ L : Set (borelApproximation (ComplexPoint Y.over) s), IsCompact L ∧
        (∀ (v : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)) (y : ComplexPoint Y.over),
          (∀ t : ℂˣ, t • y = y) → TauCeti.BalancedProduct.mk ℂˣ v y ∈ L → y ∈ K) ∧
        ∀ β ∈ representedStableMapHomologyClasses Y.over d,
          ∀ stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
            (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
          IsGeometricStableMapBorelStage Y n β s stage →
          ∀ (x : ComplexPoint stage.P)
            (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨op S⟩),
            (stage.M PUnit.unit).str m = 𝟙 S →
            (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m).down.as = x.left →
            stage.pr i x ∈ L := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let D := representedStableMapHomologyClasses Y.over d
  letI : Finite D := (representedStableMapHomologyClasses_finite Y d).to_subtype
  let marks (b : D) : Set (ComplexPoint Y.over) :=
    letI := degreeStableMapProperty_isClosed Y n b.val
    {y | ∃ ξ : (degreeStableMapProperty Y n b.val).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
      markedMapMark n i ξ.obj = y}
  let K := ⋃ b : D, marks b
  have hk : IsCompact K := isCompact_iUnion (f := marks) (fun b =>
    isCompact_markedMapImage Y n b.val i)
  refine ⟨K, hk, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
    letI := degreeStableMapProperty_isClosed Y n b.val
    obtain ⟨ξ, hξ⟩ := hb
    let _ : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
    let _ : Smooth Y.structureMap := Y.smooth
    let _ : IsGrothendieckProjective Y.structureMap :=
      smoothProjectiveComplexVariety_isGrothendieckProjective Y
    let F : Stack.GenusZeroStableMap Y.over n b.val (Over.mk (𝟙 S)) :=
      { toStableMap := ⟨ξ.obj, degreeStableMapProperty_stable ξ.property⟩
        fiber_class := markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n (Over.mk (𝟙 S))
          ξ.obj b.val (degreeStableMapProperty_degree ξ.property) }
    exact ⟨b.val, F, quotient_mk_markedMapPointImageCycle_eq Y d F b.property, hξ⟩
  intro s
  let V := Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)
  let sph := Metric.sphere (0 : Fin (s+1) → ℂ) 1
  let incl : sph → V := fun w => ⟨w.val, by
    intro hw
    have h : dist w.val 0 = 1 := w.property
    rw [hw, dist_self] at h
    exact zero_ne_one h⟩
  have hi : Continuous incl := continuous_subtypeVal.subtype_mk _
  let C := incl '' Set.univ
  have hc : IsCompact C := isCompact_univ.image hi
  have hcov : ∀ q : borelApproximation PUnit.{1} s, ∃ v ∈ C,
      q = TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit := by
    intro q
    refine TauCeti.BalancedProduct.ind ?_ q
    intro v y
    cases y
    let r : ℝ := ‖(v : Fin (s + 1) → ℂ)‖
    have hr : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr v.property
    let t : ℂˣ := Units.mk0 ((r⁻¹ : ℝ) : ℂ) (by
      exact_mod_cast (inv_ne_zero (ne_of_gt hr)))
    have htv : (t : ℂ) = ((r⁻¹ : ℝ) : ℂ) := rfl
    have htnorm : ‖(t : ℂ)‖ = r⁻¹ := by
      rw [htv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hnorm : ‖((t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :
        Fin (s + 1) → ℂ)‖ = 1 := by
      change ‖(t : ℂ) • (v : Fin (s + 1) → ℂ)‖ = 1
      rw [norm_smul, htnorm]
      dsimp [r]
      exact inv_mul_cancel₀ (ne_of_gt hr)
    refine ⟨t • v, ?_, ?_⟩
    · refine ⟨⟨(t • v).val, ?_⟩, Set.mem_univ _, rfl⟩
      change dist (t • v).val 0 = 1
      rw [dist_zero_right]
      exact hnorm
    · symm
      exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t, rfl, Subsingleton.elim _ _⟩
  let f : V × ComplexPoint Y.over → borelApproximation (ComplexPoint Y.over) s :=
    fun z => TauCeti.BalancedProduct.mk ℂˣ z.1 z.2
  have hf : Continuous f :=
    continuous_quotient_mk' (s := MulAction.orbitRel ℂˣ (V × ComplexPoint Y.over))
  refine ⟨f '' (C ×ˢ K), (hc.prod hk).image hf, ?_, ?_⟩
  · rintro v y hy ⟨⟨w, z⟩, ⟨-, hz⟩, he⟩
    change TauCeti.BalancedProduct.mk ℂˣ w z = TauCeti.BalancedProduct.mk ℂˣ v y at he
    obtain ⟨t, -, ht⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp he
    exact (ht.symm.trans (hy t)) ▸ hz
  intro β hβ stage h x m hm he
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨v, hv, ξ, hξ, -⟩ := stage_pr_family_on_ev Y h C hcov i i m hm
  let y : ComplexPoint Y.over := markedMapMark n i ξ.obj
  have hy : y ∈ K := Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, ξ, rfl⟩
  refine ⟨(v, y), ⟨hv, hy⟩, ?_⟩
  exact hξ.symm.trans (congrArg (stage.pr i) (Over.OverMorphism.ext he))

end HodgeAtoms

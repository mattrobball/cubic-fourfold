module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.smooth_curve_image_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.one_cycle_pairing_vanishing_cycle_class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_homology_torsion_of_rationalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)

namespace HodgeAtoms

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Two effective integral homology curve classes with the same numerical image
differ by a torsion homology class. -/
@[blueprint "integral_to_numerical_difference_torsion"]
theorem integralToNumericalCurveClass_difference_torsion
    (Y : SmoothProjectiveComplexVariety)
    (β₁ β₂ : ↥(projectiveEffectiveCurveHomology Y.over))
    (h : integralToNumericalCurveClass Y.over β₁ =
      integralToNumericalCurveClass Y.over β₂) :
    ∃ n : ℕ, n ≠ 0 ∧ n • (β₁.1 - β₂.1) = 0 := by
  classical
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  haveI : SmoothOfRelativeDimension d Y.over.hom := hd
  haveI : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice
          (AlgebraicGeometry.IsProjective.nonempty_presentation
            (f := Y.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  haveI : AlgebraicGeometry.IsNoetherian Y.over.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective Y.over
  haveI : IsLocallyNoetherian Y.over.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  haveI : IsProjective Y.over.hom := Y.projective
  haveI : AlgebraicGeometry.IsProper Y.over.hom := inferInstance
  haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.over.hom)
  haveI : CompactSpace (ComplexPoint Y.over) := proper_analytic_points_compact Y.over
  haveI : Module.Finite ℤ
      (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2) :=
    compact_integral_homology_finite (d := d) (ComplexPoint Y.over) 2
  set T := TopCat.of (ComplexPoint Y.over) with hT
  set cl : oneCycleGroup Y.over.left →+ Singular.Homology ℚ T 2 :=
    (projectiveCycleClass Y.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp
        ((TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Y.over.left) (k := 1)).comp
          (AddSubgroup.inclusion (show oneCycleGroup Y.over.left ≤
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.over.left 1 from
            fun _ hZ => TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr
              (fun x hx => TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
                ⟨1, hZ x hx, rfl⟩))))) with hcldef
  set rat : Singular.IntegralSingularHomology 2 T →+ Singular.Homology ℚ T 2 :=
    ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2).comp
      (IntegralKronecker.homologyComparison T 2).toAddMonoidHom with hratdef
  have hrep : ∀ β : ↥(projectiveEffectiveCurveHomology Y.over),
      ∃ z : oneCycleGroup Y.over.left,
        integralToNumericalCurveClass Y.over β =
            QuotientAddGroup.mk' _ z ∧
          cl z = rat β.1 := by
    intro β
    have key : ∀ x (hx : x ∈ AddSubmonoid.closure
          {β | IsOrientedProjectiveCurveImage Y.over β}),
        ∃ z : oneCycleGroup Y.over.left,
          integralToNumericalCurveClass Y.over
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ =
            QuotientAddGroup.mk' _ z ∧
          cl z = rat x := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        change IsOrientedProjectiveCurveImage Y.over x at hx
        rw [isOrientedProjectiveCurveImage_iff] at hx
        obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ := hx
        haveI : ConnectedSpace C.left := hConnected
        haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
        haveI : IsProjective C.hom := hProjective
        haveI : AlgebraicGeometry.IsNoetherian C.left :=
          TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
        refine ⟨imageCycle f.left, ?_, ?_⟩
        · exact (integralToNumericalCurveClass_apply_generator Y.over C f c hc).trans
            (numericalCurveClassOfMap_mk Y.over.hom f.left)
        · exact smoothCurveImageCycleClass Y.over C f c hc
      | zero =>
        refine ⟨0, ?_, ?_⟩
        · show integralToNumericalCurveClass Y.over
              (0 : ↥(projectiveEffectiveCurveHomology Y.over)) =
            QuotientAddGroup.mk' _ 0
          simp
        · simp
      | add x y _hx _hy ihx ihy =>
        obtain ⟨zx, hzxφ, hzxcl⟩ := ihx
        obtain ⟨zy, hzyφ, hzycl⟩ := ihy
        refine ⟨zx + zy, ?_, ?_⟩
        · show integralToNumericalCurveClass Y.over
              ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact _hx⟩ +
                ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact _hy⟩ :
                ↥(projectiveEffectiveCurveHomology Y.over))) = _
          rw [map_add, hzxφ, hzyφ, map_add]
        · show cl (zx + zy) = rat (x + y)
          rw [map_add, map_add, hzxcl, hzycl]
    exact key β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)
  obtain ⟨z₁, hz₁φ, hz₁cl⟩ := hrep β₁
  obtain ⟨z₂, hz₂φ, hz₂cl⟩ := hrep β₂
  have hmk : QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left,
          (oneCyclePairing Y.over.hom L).ker) z₁ =
      QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left,
          (oneCyclePairing Y.over.hom L).ker) z₂ := by
    rw [← hz₁φ, ← hz₂φ]
    exact h
  have hmem : z₁ - z₂ ∈ ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left,
      (oneCyclePairing Y.over.hom L).ker :=
    (QuotientAddGroup.eq_iff_sub_mem).mp (by simpa using hmk)
  have hvanish : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left,
      oneCyclePairing Y.over.hom L (z₁ - z₂) = 0 :=
    fun L => AddSubgroup.mem_iInf.mp hmem L
  have hcl0 : cl (z₁ - z₂) = 0 :=
    oneCyclePairingVanishing_cycleClass_eq_zero Y.over d (z₁ - z₂) hvanish
  have hrat0 : rat (β₁.1 - β₂.1) = 0 := by
    have hsub : cl (z₁ - z₂) = rat (β₁.1 - β₂.1) := by
      rw [map_sub, map_sub, hz₁cl, hz₂cl]
    rw [hsub] at hcl0
    exact hcl0
  -- The ULift integral class of the difference and its rationalization.
  set c : ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj T) :=
    (TauCeti.uliftIntHomologyIso T 2).inv.hom
      (IntegralKronecker.homologyComparison T 2 (β₁.1 - β₂.1)) with hcdef
  have hc0 : (TauCeti.uliftIntHomologyIso T 2).hom.hom c =
      IntegralKronecker.homologyComparison T 2 (β₁.1 - β₂.1) := by
    rw [hcdef]
    erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
    rfl
  have hbridge : ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
        (ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap))).app T ≫
      ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
        (ModuleCat.of ℚ ℚ) 2).inv.app T).hom c) = rat (β₁.1 - β₂.1) := by
    have hCoeff := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.1 T 2
    simp only [Iso.symm_inv,
      CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hCoeff
    have hChain := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.1 T
    have hCast := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).1
    have hcoeff_eq : (ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap)) =
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom ≫
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      erw [ModuleCat.hom_comp, LinearMap.comp_apply, hCast]
      rfl
    have hc0map : (TauCeti.uliftIntHomologyIso T 2).hom.hom c =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
          (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom).app T).hom c := by
      rw [uliftIntHomologyIso_eq_mapIso]
      rfl
    change _ = (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
      (IntegralKronecker.homologyComparison T 2 (β₁.1 - β₂.1))
    rw [hCoeff, ← hc0, hc0map, hcoeff_eq]
    erw [Functor.map_comp, NatTrans.comp_app]
    have hsem : ∀ (M : Homology ℤ T 2 ⟶
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (Homology ℚ T 2))
        (y : Homology ℤ T 2),
        ((ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℚ) (Homology ℤ T 2)
          (Homology ℚ T 2)).symm M).toAddMonoidHom y = M.hom y := fun M y => rfl
    rw [hsem]
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    rw [hChain]
    erw [HomologicalComplex.homologyMap_comp]
    erw [Category.assoc]
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hmorph : ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
          (ModuleCat.of ℚ ℚ) 2).inv.app T =
        HomologicalComplex.homologyMap
            ((SSet.chainComplexFunctorObjCompMapIso
              (ModuleCat.restrictScalars (Int.castRingHom ℚ))
              (ModuleCat.of ℚ ℚ)).inv.app (TopCat.toSSet.obj T)) 2 ≫
          (((SingularChainComplex ℚ T).sc 2).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom := by
      erw [CategoryTheory.Functor.singularHomologyFunctorObjCompIso_inv_app,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
      congr 2
      erw [CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
    erw [hmorph, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply]
  have hc0' : ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
        (ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap))).app T ≫
      ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
        (ModuleCat.of ℚ ℚ) 2).inv.app T).hom c) = 0 :=
    hbridge.trans hrat0
  obtain ⟨n, hn, hnc⟩ :=
    integralHomology_torsion_of_rationalization_eq_zero T 2 c hc0'
  refine ⟨n, hn, ?_⟩
  apply (IntegralKronecker.homologyComparison T 2).injective
  show IntegralKronecker.homologyComparison T 2 (n • (β₁.1 - β₂.1)) =
    IntegralKronecker.homologyComparison T 2 0
  rw [map_nsmul, map_zero, ← hc0]
  let F := (TauCeti.uliftIntHomologyIso T 2).hom.hom
  exact (map_nsmul F n c).symm.trans
    ((congrArg (fun x => F x) hnc).trans (map_zero F))

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.FormalGlueingModulesEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

private lemma isIso_counit_shift
    {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} [F.CommShift ℤ] [G.CommShift ℤ]
    (A₀ A : F ⊣ G) (k : ℤ) {Y : 𝒟}
    [IsIso (A₀.counit.app ((shiftFunctor 𝒟 (-k)).obj Y))] :
    IsIso (A.counit.app Y) := by
  let eC := shiftEquiv' 𝒞 k (-k) (add_neg_cancel k)
  let eD := shiftEquiv' 𝒟 k (-k) (add_neg_cancel k)
  let α : eC.inverse ⋙ F ⋙ eD.functor ≅ F :=
    Functor.isoWhiskerLeft eC.inverse (F.commShiftIso k).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eC.counitIso F ≪≫
      Functor.leftUnitor F
  let β : eD.inverse ⋙ G ⋙ eC.functor ≅ G :=
    Functor.isoWhiskerLeft eD.inverse (G.commShiftIso k).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eD.counitIso G ≪≫
      Functor.leftUnitor G
  let A_comp : (eC.inverse ⋙ F ⋙ eD.functor) ⊣ (eD.inverse ⋙ G ⋙ eC.functor) :=
    eC.symm.toAdjunction.comp (A₀.comp eD.toAdjunction)
  let A' : F ⊣ G := (A_comp.ofNatIsoLeft α).ofNatIsoRight β
  have hcomp : IsIso (A_comp.counit.app Y) := by
    simp only [A_comp, Adjunction.comp_counit_app, Functor.comp_map, Functor.comp_obj]
    have _ : IsIso (eC.symm.toAdjunction.counit.app (G.obj (eD.inverse.obj Y))) :=
      inferInstanceAs (IsIso (eC.unitIso.inv.app _))
    have _ : IsIso (eD.toAdjunction.counit.app Y) :=
      inferInstanceAs (IsIso (eD.counitIso.hom.app Y))
    have _ : IsIso (A₀.counit.app (eD.inverse.obj Y)) := by
      dsimp [eD]
      infer_instance
    infer_instance
  have hA' : IsIso (A'.counit.app Y) := by
    simp only [A', Adjunction.ofNatIsoRight_counit, Adjunction.ofNatIsoLeft_counit,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  exact Stacks.CategoryTheory.Adjunction.isIso_counit_app_of_isIso_counit_app A' A Y hA'

/-- Descent assembly at a single degree, counit form. For a morphism
`φ : (D, K, S) → (C, J, R)` of small ringed topoi whose ordinary module adjunction
(pullback `φ^*` left adjoint to the direct image `φ_*`) is invertible at `N`, a module
sheaf on `(D, K, S)`, whose unbounded total direct image of `N` placed in degree zero
has cohomology only in degree zero, and whose canonical cochain comparison, evaluated
on `φ_* N` placed in degree zero, is invertible, the counit of any adjunction between
the total left derived pullback and the unbounded total direct image is invertible at
`N` placed in any single degree. -/
@[blueprint "single_degree_descent_counit_iso"]
theorem singleDegreeDescentCounitIso
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (N : SheafOfModules.{w} (ringCatSheaf S)) (i : ℤ) :
    letI := _root_.Child1 φ
    IsIso ((modulePullbackDirectImageAdjunction R S φ).counit.app N) →
    (∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N)))) →
    IsIso ((ringedToposPullbackCochainComparison R S φ).app
      ((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj
        ((moduleDirectImage φ).obj N))) →
    let F := ringedToposTotalLeftPullback R S φ
    let G := unboundedTotalDirectImage φ
    ∀ A : F ⊣ G,
      IsIso (A.counit.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) i).obj N)) := by
  intro h0 hv hac F G A
  letI := _root_.Child1 φ
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let ordinary := modulePullbackDirectImageAdjunction R S φ
  let A₀ : F ⊣ G := ringedToposDerivedAdjunction R S φ ordinary
  have _ : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let _ : F.CommShift ℤ := (ringedToposTotalLeftPullback_structures R S φ).1.choose
  let Gc := Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ)
  let QR := DerivedCategory.Q (C := ModR)
  let QS := DerivedCategory.Q (C := ModS)
  let WS := HomologicalComplex.quasiIso ModS (ComplexShape.up ℤ)
  let hReplace : ∀ X : CochainComplex ModS ℤ,
      ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
    fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
  have _ : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  let β : Gc ⋙ QR ⟶ QS ⋙ G := (Gc ⋙ QR).totalRightDerivedUnit QS WS
  have _ : G.IsRightDerivedFunctor β WS := by
    dsimp [G, β, unboundedTotalDirectImage]
    infer_instance
  let _ : G.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift G β WS ℤ
  have hA₀0 : IsIso (A₀.counit.app ((DerivedCategory.singleFunctor ModS 0).obj N)) := by
    let Y0 : CochainComplex ModS ℤ := (HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj N
    have hsq := (ringedToposDerivedAdjunction_squares R S φ ordinary).2 Y0
    have hβ : IsIso (β.app Y0) := isIso_totalRightDerivedUnit_single_zero φ N hv
    have hGcIso : Gc.obj Y0 ≅
        (HomologicalComplex.single ModR (ComplexShape.up ℤ) 0).obj ((moduleDirectImage φ).obj N) :=
      (HomologicalComplex.singleMapHomologicalComplex (moduleDirectImage φ)
        (ComplexShape.up ℤ) 0).app N
    have hα : IsIso ((ringedToposPullbackCochainComparison R S φ).app (Gc.obj Y0)) := by
      have hnat := (ringedToposPullbackCochainComparison R S φ).naturality hGcIso.hom
      have : IsIso ((ringedToposPullbackCochainComparison R S φ).app (Gc.obj Y0) ≫
          ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QS).map hGcIso.hom) := by
        rw [← hnat]
        infer_instance
      exact IsIso.of_isIso_comp_right _
        (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QS).map hGcIso.hom)
    have hord : IsIso (((Adjunction.mapHomologicalComplex ordinary) (ComplexShape.up ℤ)).counit.app Y0) :=
        by
      have hcomp : ∀ q, IsIso ((((Adjunction.mapHomologicalComplex ordinary) (ComplexShape.up ℤ)).counit.app Y0).f q) := by
        intro q
        by_cases hq : q = 0
        · subst hq
          simp only [Adjunction.mapHomologicalComplex_counit_app_f]
          have e0 : Y0.X 0 ≅ N := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N
          have hnat := ordinary.counit.naturality e0.hom
          simp only [Functor.id_map] at hnat
          have : IsIso (ordinary.counit.app (Y0.X 0) ≫ e0.hom) := by
            rw [← hnat]
            infer_instance
          exact IsIso.of_isIso_comp_right _ e0.hom
        · have hZ : Limits.IsZero (Y0.X q) :=
            HomologicalComplex.isZero_single_obj_X _ _ _ _ hq
          have hZL : Limits.IsZero ((modulePullback R S φ).obj ((moduleDirectImage φ).obj (Y0.X q))) :=
            (modulePullback R S φ).map_isZero ((moduleDirectImage φ).map_isZero hZ)
          exact ⟨⟨0, hZL.eq_of_src _ _, hZ.eq_of_src _ _⟩⟩
      let e := HomologicalComplex.Hom.isoOfComponents (fun q => asIso
        ((((Adjunction.mapHomologicalComplex ordinary) (ComplexShape.up ℤ)).counit.app Y0).f q)) (by
          intro q₁ q₂ _
          exact (((Adjunction.mapHomologicalComplex ordinary) (ComplexShape.up ℤ)).counit.app Y0).comm q₁
              q₂)
      exact inferInstanceAs (IsIso e.hom)
    have hRHS : IsIso (F.map (β.app Y0) ≫ A₀.counit.app (QS.obj Y0)) := by
      rw [hsq]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.map (β.app Y0)) (A₀.counit.app (QS.obj Y0))
  have hshiftIso : (shiftFunctor (DerivedCategory ModS) (-(-i))).obj
      ((DerivedCategory.singleFunctor ModS i).obj N) ≅
      (DerivedCategory.singleFunctor ModS 0).obj N :=
    ((DerivedCategory.singleFunctors ModS).shiftIso (-(-i)) 0 i (by omega)).app N
  have hA₀Shift : IsIso (A₀.counit.app
      ((shiftFunctor (DerivedCategory ModS) (-(-i))).obj
        ((DerivedCategory.singleFunctor ModS i).obj N))) := by
    have hnat := A₀.counit.naturality hshiftIso.hom
    simp only [Functor.id_map] at hnat
    have : IsIso (A₀.counit.app _ ≫ hshiftIso.hom) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _ hshiftIso.hom
  exact isIso_counit_shift A₀ A (-i)

end CategoryTheory.Sheaf

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

private lemma isIso_unit_of_same_functors
    {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞}
    (A₀ A : F ⊣ G) {X : 𝒞} [IsIso (A₀.unit.app X)] :
    IsIso (A.unit.app X) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app A₀ A X
  rw [← h]
  infer_instance

private lemma isIso_unit_shift
    {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} [F.CommShift ℤ] [G.CommShift ℤ]
    (A₀ A : F ⊣ G) (k : ℤ) {X : 𝒞}
    [IsIso (A₀.unit.app ((shiftFunctor 𝒞 (-k)).obj X))] :
    IsIso (A.unit.app X) := by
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
  have hcomp : IsIso (A_comp.unit.app X) := by
    simp only [A_comp, Adjunction.comp_unit_app, Functor.comp_obj, Equivalence.symm_functor]
    have _ : IsIso (eC.symm.toAdjunction.unit.app X) :=
      inferInstanceAs (IsIso (eC.counitIso.inv.app X))
    have _ : IsIso (eD.toAdjunction.unit.app (F.obj (eC.inverse.obj X))) :=
      inferInstanceAs (IsIso (eD.unitIso.hom.app _))
    have _ : IsIso (A₀.unit.app (eC.inverse.obj X)) := by
      dsimp [eC]
      infer_instance
    infer_instance
  have hA' : IsIso (A'.unit.app X) := by
    simp only [A', Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoLeft_unit,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  exact isIso_unit_of_same_functors A' A

private lemma isIso_adj_unit_single_zero
    {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
    {L : 𝒜 ⥤ ℬ} {R : ℬ ⥤ 𝒜} (adj : L ⊣ R) [L.Additive] [R.Additive]
    (M : 𝒜) [IsIso (adj.unit.app M)] :
    IsIso (((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app
      ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj M)) := by
  let X0 : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj M
  have hcomp : ∀ q, IsIso ((((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app X0).f q)
      := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp only [Adjunction.mapHomologicalComplex_unit_app_f]
      have e0 : X0.X 0 ≅ M := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
      have hnat := adj.unit.naturality e0.hom
      simp only [Functor.id_map] at hnat
      have : IsIso (adj.unit.app (X0.X 0) ≫ (L ⋙ R).map e0.hom) := by
        rw [← hnat]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((L ⋙ R).map e0.hom)
    · have hZ : Limits.IsZero (X0.X q) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hq
      have hZR : Limits.IsZero (R.obj (L.obj (X0.X q))) := R.map_isZero (L.map_isZero hZ)
      exact ⟨⟨0, hZ.eq_of_src _ _, hZR.eq_of_src _ _⟩⟩
  let e := HomologicalComplex.Hom.isoOfComponents (fun q => asIso
    ((((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app X0).f q)) (by
      intro q₁ q₂ _
      exact (((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app X0).comm q₁ q₂)
  exact inferInstanceAs (IsIso e.hom)

/-- Descent assembly at a single degree. For a morphism of small ringed topoi, assume
that ordinary module pullback is exact, the ordinary module adjunction is invertible at
`M`, and the unbounded total direct image of the ordinary pullback of `M` placed in
degree zero has cohomology only in degree zero. Then the unit of any adjunction between
the total left derived pullback and the unbounded total direct image is invertible at
`M` placed in any single degree. -/
@[blueprint "single_degree_descent_unit_iso"]
theorem singleDegreeDescentUnitIso
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [_hAdd : (moduleDirectImage φ).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf R)) (i : ℤ)
    (h0 : IsIso ((modulePullbackDirectImageAdjunction R S φ).unit.app M))
    (hpull : Limits.PreservesFiniteLimits (modulePullback R S φ))
    (hv : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj
            ((modulePullback R S φ).obj M))))) :
    let F := ringedToposTotalLeftPullback R S φ
    let G := unboundedTotalDirectImage φ
    ∀ A : F ⊣ G,
      IsIso (A.unit.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) i).obj M)) := by
  intro F G A
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let ordinary := modulePullbackDirectImageAdjunction R S φ
  let A₀ : F ⊣ G := ringedToposDerivedAdjunction R S φ ordinary
  have _ : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let _ : F.CommShift ℤ := (ringedToposTotalLeftPullback_structures R S φ).1.choose
  let Fc := Functor.mapHomologicalComplex (modulePullback R S φ) (ComplexShape.up ℤ)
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
  have hA₀0 : IsIso (A₀.unit.app ((DerivedCategory.singleFunctor ModR 0).obj M)) := by
    let X0 : CochainComplex ModR ℤ := (HomologicalComplex.single ModR (ComplexShape.up ℤ) 0).obj M
    have hsq := (ringedToposDerivedAdjunction_squares R S φ ordinary).1 X0
    have hα : IsIso ((ringedToposPullbackCochainComparison R S φ).app X0) := by
      have _ : Limits.PreservesColimitsOfSize.{0, 0} (modulePullback R S φ) :=
        ordinary.leftAdjoint_preservesColimits
      have _ : Limits.PreservesFiniteColimits (modulePullback R S φ) := inferInstance
      have _ : Limits.PreservesFiniteLimits (modulePullback R S φ) := hpull
      obtain ⟨hLiftIso, _⟩ := (ringedToposTotalLeftPullback_structures R S φ).2.2
      let FH := (modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ)
      let QhR := DerivedCategory.Qh (C := ModR)
      let QhS := DerivedCategory.Qh (C := ModS)
      have _ : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)) :=
        (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
      let ε := (FH ⋙ QhS).totalLeftDerivedCounit QhR
        (HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ))
      let LF := (FH ⋙ QhS).totalLeftDerived QhR
        (HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ))
      have hfac := Functor.leftDerived_fac LF ε
        (HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ))
        (modulePullback R S φ).mapDerivedCategory
        (modulePullback R S φ).mapDerivedCategoryFactorsh.hom
      have hε : IsIso ε := by
        let w := Functor.whiskerLeft QhR (LF.leftDerivedLift ε
            (HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ))
            (modulePullback R S φ).mapDerivedCategory
            (modulePullback R S φ).mapDerivedCategoryFactorsh.hom)
        have hcompIso : IsIso (w ≫ ε) := by
          rw [hfac]
          infer_instance
        exact IsIso.of_isIso_comp_left w ε
      unfold ringedToposPullbackCochainComparison
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj, isIso_comp_left_iff, isIso_comp_right_iff]
      exact inferInstanceAs (IsIso (ε.app ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj X0)))
    have hFcIso : Fc.obj X0 ≅
        (HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj ((modulePullback R S φ).obj M) :=
      (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S φ)
        (ComplexShape.up ℤ) 0).app M
    have hβ0 : IsIso (β.app ((HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj
        ((modulePullback R S φ).obj M))) :=
      isIso_totalRightDerivedUnit_single_zero φ ((modulePullback R S φ).obj M) hv
    have hβ : IsIso (β.app (Fc.obj X0)) := by
      have hnat := β.naturality hFcIso.hom
      have : IsIso (β.app (Fc.obj X0) ≫ (QS ⋙ G).map hFcIso.hom) := by
        rw [← hnat]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((QS ⋙ G).map hFcIso.hom)
    have hord : IsIso (((Adjunction.mapHomologicalComplex ordinary) (ComplexShape.up ℤ)).unit.app X0) :=
      isIso_adj_unit_single_zero ordinary M
    have hLHS : IsIso (A₀.unit.app (QR.obj X0) ≫ G.map ((ringedToposPullbackCochainComparison R S φ).app X0)) := by
      rw [hsq]
      infer_instance
    exact IsIso.of_isIso_comp_right (A₀.unit.app (QR.obj X0))
      (G.map ((ringedToposPullbackCochainComparison R S φ).app X0))
  have hshiftIso : (shiftFunctor (DerivedCategory ModR) (-(-i))).obj
      ((DerivedCategory.singleFunctor ModR i).obj M) ≅
      (DerivedCategory.singleFunctor ModR 0).obj M :=
    ((DerivedCategory.singleFunctors ModR).shiftIso (-(-i)) 0 i (by omega)).app M
  have hA₀Shift : IsIso (A₀.unit.app
      ((shiftFunctor (DerivedCategory ModR) (-(-i))).obj
        ((DerivedCategory.singleFunctor ModR i).obj M))) := by
    have hnat := A₀.unit.naturality hshiftIso.hom
    simp only [Functor.id_map] at hnat
    have : IsIso (A₀.unit.app _ ≫ (F ⋙ G).map hshiftIso.hom) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((F ⋙ G).map hshiftIso.hom)
  exact isIso_unit_shift A₀ A (-i)

end CategoryTheory.Sheaf

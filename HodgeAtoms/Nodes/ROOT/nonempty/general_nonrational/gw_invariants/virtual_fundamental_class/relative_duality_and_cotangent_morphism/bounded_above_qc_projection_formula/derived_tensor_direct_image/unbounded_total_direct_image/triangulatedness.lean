module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)


universe w

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- For every morphism of small ringed topoi and every choice of the derived
category localizations realizing `D(Mod S)` and `D(Mod R)`, the unbounded total
right-derived module direct image exists and is triangulated. The canonical
`HasDerivedCategory` parameters express those choices, and the shift structure
is induced by applying the existing additive module direct image degreewise to
complexes and localizing. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness"]
theorem unboundedTotalDirectImage_isTriangulated
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))] :
    ∃ hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive,
    ∃ hDerived :
      ( @Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
          (CategoryTheory.Sheaf.moduleDirectImage φ)
          (Functor.preservesZeroMorphisms_of_additive
            (CategoryTheory.Sheaf.moduleDirectImage φ))
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)),
    letI := hAdd
    letI := hDerived
    let F := @Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
      (CategoryTheory.Sheaf.moduleDirectImage φ)
      (Functor.preservesZeroMorphisms_of_additive
        (CategoryTheory.Sheaf.moduleDirectImage φ)) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q
    let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
      (ComplexShape.up ℤ)
    letI : (F.totalRightDerived DerivedCategory.Q W).CommShift ℤ :=
      Functor.IsRightDerivedFunctor.commShift
        (F.totalRightDerived DerivedCategory.Q W)
        (F.totalRightDerivedUnit DerivedCategory.Q W) W ℤ
    (F.totalRightDerived DerivedCategory.Q W).IsTriangulated := by
  classical
  -- Step 1: Additivity of `moduleDirectImage φ`.
  have hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive := by
    refine ⟨fun {M N} h₁ h₂ => ?_⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let f := φ.geometric
    let : MonoidalCategory (Sheaf J (Type w)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    let : MonoidalCategory (Sheaf K (Type w)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    let : BraidedCategory (Sheaf J (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (Sheaf K (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    have : Limits.PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
    have : Limits.PreservesFiniteProducts f.R := inferInstance
    let : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
    let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
    let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let XN := under.obj N
    let : AddGrpObj XN := CategoryTheory.Sheaf.moduleSheafAdditiveObject S N
    let : AddGrpObj (f.R.obj XN) := f.R.addGrpObjObj
    have hSumUnder : under.map (h₁ + h₂) =
        CartesianMonoidalCategory.lift (under.map h₁) (under.map h₂) ≫
          AddMonObj.add (X := XN) := by
      apply InducedCategory.hom_ext
      ext U z
      rfl
    have hLift : f.R.map (CartesianMonoidalCategory.lift (under.map h₁) (under.map h₂)) =
        CartesianMonoidalCategory.lift (f.R.map (under.map h₁)) (f.R.map (under.map h₂)) ≫
          Functor.LaxMonoidal.μ f.R XN XN := by
      rw [← cancel_mono (Functor.OplaxMonoidal.δ f.R XN XN)]
      simp only [Category.assoc, Functor.Monoidal.μ_δ]
      rw [Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← f.R.map_comp,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← f.R.map_comp,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hSumPush : f.R.map (under.map (h₁ + h₂)) =
        CartesianMonoidalCategory.lift (f.R.map (under.map h₁)) (f.R.map (under.map h₂)) ≫
          AddMonObj.add (X := f.R.obj XN) := by
      rw [hSumUnder, f.R.map_comp, hLift, Category.assoc]
      rfl
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hSumPush) V) x
    exact happ
  -- Steps 2-6 proved abstractly over arbitrary abelian categories `A, B` with K-injective replacements.
  have hGeneral : ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
      (G : A ⥤ B) [G.Additive]
      (_hKInj : ∀ K : CochainComplex A ℤ,
        ∃ (I : CochainComplex A ℤ) (i : K ⟶ I), QuasiIso i ∧ CochainComplex.IsKInjective I),
      ∃ hDerived :
        (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
          (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)),
        have := hDerived
        let F := G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
        let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
        letI : (F.totalRightDerived DerivedCategory.Q W).CommShift ℤ :=
          Functor.IsRightDerivedFunctor.commShift
            (F.totalRightDerived DerivedCategory.Q W)
            (F.totalRightDerivedUnit DerivedCategory.Q W) W ℤ
        (F.totalRightDerived DerivedCategory.Q W).IsTriangulated := by
    intro A B _ _ _ _ _ _ G _ hKInj
    let qA : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let qB : CochainComplex B ℤ ⥤ HomotopyCategory B (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient B (ComplexShape.up ℤ)
    let QhA : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
    let QhB : HomotopyCategory B (ComplexShape.up ℤ) ⥤ DerivedCategory B := DerivedCategory.Qh
    let QA : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
    let QB : CochainComplex B ℤ ⥤ DerivedCategory B := DerivedCategory.Q
    let F₀ : CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
      G.mapHomologicalComplex (ComplexShape.up ℤ)
    let F : CochainComplex A ℤ ⥤ DerivedCategory B := F₀ ⋙ QB
    let W : MorphismProperty (CochainComplex A ℤ) :=
      HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
    let Fh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory B :=
      G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QhB
    -- Step 2: Equivalence `P.FullSubcategory ≌ DerivedCategory A` for K-injective complexes.
    let P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
      (HomotopyCategory.subcategoryAcyclic A).rightOrthogonal
    let E : P.FullSubcategory ⥤ DerivedCategory A := P.ι ⋙ QhA
    have hBij : ∀ (X : HomotopyCategory A (ComplexShape.up ℤ))
        (Y : HomotopyCategory A (ComplexShape.up ℤ)), P Y →
        Function.Bijective (QhA.map : (X ⟶ Y) → (QhA.obj X ⟶ QhA.obj Y)) :=
      fun X Y hY => ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hY QhA X
    let hE_ff : E.FullyFaithful :=
      { preimage := fun {X Y} f =>
          P.fullyFaithfulι.preimage
            ((Equiv.ofBijective QhA.map (hBij (P.ι.obj X) (P.ι.obj Y) Y.property)).symm f)
        map_preimage := fun {X Y} f => by
          change QhA.map (P.ι.map _) = f
          rw [P.fullyFaithfulι.map_preimage]
          exact (Equiv.ofBijective QhA.map
            (hBij (P.ι.obj X) (P.ι.obj Y) Y.property)).apply_symm_apply f
        preimage_map := fun {X Y} f => by
          apply P.fullyFaithfulι.map_injective
          rw [P.fullyFaithfulι.map_preimage]
          exact (Equiv.ofBijective QhA.map
            (hBij (P.ι.obj X) (P.ι.obj Y) Y.property)).symm_apply_apply _ }
    have hE_essSurj : E.EssSurj := by
      refine ⟨fun X => ?_⟩
      let K₀ : CochainComplex A ℤ := QA.objPreimage X
      obtain ⟨I, i, hi, hI⟩ := hKInj K₀
      have : QuasiIso i := hi
      have : CochainComplex.IsKInjective I := hI
      have hPI : P (qA.obj I) := CochainComplex.IsKInjective.rightOrthogonal I
      exact ⟨⟨qA.obj I, hPI⟩,
        ⟨(DerivedCategory.quotientCompQhIso A).app I ≪≫ (asIso (QA.map i)).symm ≪≫
          QA.objObjPreimageIso X⟩⟩
    have hE_equiv : E.IsEquivalence := by
      have := hE_ff.full
      have := hE_ff.faithful
      have := hE_essSurj
      exact {}
    -- Step 3: Reflective adjunction `QhA ⋙ E.inv ⊣ P.ι` and right derived functor `RF` of `Fh`.
    let eE : P.FullSubcategory ≌ DerivedCategory A := E.asEquivalence
    let RF : DerivedCategory A ⥤ DerivedCategory B := eE.inverse ⋙ P.ι ⋙ Fh
    let ηApp : ∀ (X : HomotopyCategory A (ComplexShape.up ℤ)),
        X ⟶ P.ι.obj (eE.inverse.obj (QhA.obj X)) :=
      fun X => (Equiv.ofBijective QhA.map
        (hBij X (P.ι.obj (eE.inverse.obj (QhA.obj X))) (eE.inverse.obj (QhA.obj X)).property)).symm
        (eE.counitIso.inv.app (QhA.obj X))
    have hηApp : ∀ X, QhA.map (ηApp X) = eE.counitIso.inv.app (QhA.obj X) :=
      fun X => (Equiv.ofBijective QhA.map
        (hBij X (P.ι.obj (eE.inverse.obj (QhA.obj X)))
          (eE.inverse.obj (QhA.obj X)).property)).apply_symm_apply _
    let η : 𝟭 (HomotopyCategory A (ComplexShape.up ℤ)) ⟶ QhA ⋙ eE.inverse ⋙ P.ι :=
      { app := ηApp
        naturality := fun {X Y} f => by
          apply (hBij X (P.ι.obj (eE.inverse.obj (QhA.obj Y)))
            (eE.inverse.obj (QhA.obj Y)).property).1
          simp only [Functor.id_map, Functor.comp_map, Functor.map_comp]
          rw [hηApp X, hηApp Y]
          exact eE.counitIso.inv.naturality (QhA.map f) }
    have hη_iso : ∀ (X : HomotopyCategory A (ComplexShape.up ℤ)), P X → IsIso (η.app X) := by
      intro X hX
      let invX : P.ι.obj (eE.inverse.obj (QhA.obj X)) ⟶ X :=
        (Equiv.ofBijective QhA.map (hBij (P.ι.obj (eE.inverse.obj (QhA.obj X))) X hX)).symm
          (eE.counitIso.hom.app (QhA.obj X))
      have hinvX : QhA.map invX = eE.counitIso.hom.app (QhA.obj X) :=
        (Equiv.ofBijective QhA.map
          (hBij (P.ι.obj (eE.inverse.obj (QhA.obj X))) X hX)).apply_symm_apply _
      refine ⟨⟨invX, ?_, ?_⟩⟩
      · apply (hBij X X hX).1
        dsimp
        rw [QhA.map_comp, QhA.map_id, show η.app X = ηApp X from rfl, hηApp, hinvX,
          Iso.inv_hom_id_app]
        rfl
      · apply (hBij (P.ι.obj (eE.inverse.obj (QhA.obj X)))
          (P.ι.obj (eE.inverse.obj (QhA.obj X))) (eE.inverse.obj (QhA.obj X)).property).1
        dsimp
        rw [QhA.map_comp, QhA.map_id, show η.app X = ηApp X from rfl, hηApp, hinvX,
          Iso.hom_inv_id_app]
        rfl
    let αh : Fh ⟶ QhA ⋙ RF :=
      { app := fun X => Fh.map (η.app X)
        naturality := fun {X Y} f => by
          dsimp [RF]
          rw [← Fh.map_comp, ← Fh.map_comp]
          have hnat := η.naturality f
          dsimp at hnat
          rw [hnat] }
    have hαh_iso : ∀ (X : HomotopyCategory A (ComplexShape.up ℤ)), P X → IsIso (αh.app X) := by
      intro X hX
      have := hη_iso X hX
      dsimp [αh]
      infer_instance
    have hαh_kan : RF.IsLeftKanExtension αh := by
      rw [Functor.isLeftKanExtension_iff]
      refine ⟨Limits.IsInitial.ofUniqueHom (fun s => ?_) (fun s m => ?_)⟩
      · refine StructuredArrow.homMk
          { app := fun Z => s.hom.app (P.ι.obj (eE.inverse.obj Z)) ≫
              s.right.map (eE.counitIso.hom.app Z)
            naturality := fun {Z₁ Z₂} g => by
              dsimp [RF]
              have hnat := s.hom.naturality (P.ι.map (eE.inverse.map g))
              dsimp at hnat
              rw [← Category.assoc, hnat, Category.assoc, Category.assoc,
                ← s.right.map_comp, ← s.right.map_comp]
              congr 2
              exact eE.counitIso.hom.naturality g } ?_
        ext X
        dsimp [αh]
        have hnat := s.hom.naturality (η.app X)
        dsimp at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← s.right.map_comp,
          show η.app X = ηApp X from rfl, hηApp, Iso.inv_hom_id_app]
        dsimp
        rw [s.right.map_id, Category.comp_id]
      · ext Z
        have hm := congrArg (fun t => t.app (P.ι.obj (eE.inverse.obj Z))) m.w
        dsimp [αh] at hm
        have := hαh_iso (P.ι.obj (eE.inverse.obj Z)) (eE.inverse.obj Z).property
        have hnat := m.right.naturality (eE.counitIso.hom.app Z)
        dsimp at hnat
        have hα_counit : αh.app (P.ι.obj (eE.inverse.obj Z)) ≫
            RF.map (eE.counitIso.hom.app Z) = 𝟙 _ := by
          dsimp [αh, RF]
          rw [← Fh.map_comp]
          have hcomp : η.app (P.ι.obj (eE.inverse.obj Z)) ≫
              P.ι.map (eE.inverse.map (eE.counitIso.hom.app Z)) = 𝟙 _ := by
            apply (hBij (P.ι.obj (eE.inverse.obj Z)) (P.ι.obj (eE.inverse.obj Z))
              (eE.inverse.obj Z).property).1
            dsimp [η]
            rw [QhA.map_comp, QhA.map_id, hηApp]
            have hcn := eE.counitIso.inv.naturality (eE.counitIso.hom.app Z)
            dsimp at hcn
            exact hcn.symm.trans (by simp [Iso.hom_inv_id_app]; rfl)
          dsimp at hcomp
          rw [hcomp, Fh.map_id]
        dsimp at hα_counit
        have hmul := congrArg (fun k => αh.app (P.ι.obj (eE.inverse.obj Z)) ≫ k) hnat
        dsimp at hmul
        rw [← Category.assoc, hα_counit, Category.id_comp, ← Category.assoc] at hmul
        change m.right.app Z =
          s.hom.app (P.ι.obj (eE.inverse.obj Z)) ≫ s.right.map (eE.counitIso.hom.app Z)
        rw [hmul]
        exact congrArg (fun k => k ≫ s.right.map (eE.counitIso.hom.app Z)) hm
    -- Step 4: Pull back `αh` along `qA` to get `α : F ⟶ QA ⋙ RF` and `HasRightDerivedFunctor`.
    let eF : qA ⋙ Fh ≅ F :=
      (Functor.associator qA (G.mapHomotopyCategory (ComplexShape.up ℤ)) QhB).symm ≪≫
        Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) QhB ≪≫
        Functor.associator F₀ qB QhB ≪≫
        Functor.isoWhiskerLeft F₀ (DerivedCategory.quotientCompQhIso B)
    let eQ : qA ⋙ QhA ≅ QA := DerivedCategory.quotientCompQhIso A
    let α : F ⟶ QA ⋙ RF :=
      eF.inv ≫ Functor.whiskerLeft qA αh ≫ (Functor.associator qA QhA RF).inv ≫
        Functor.whiskerRight eQ.hom RF
    have hα_derived : RF.IsRightDerivedFunctor α W := by
      rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension, Functor.isLeftKanExtension_iff]
      refine ⟨Limits.IsInitial.ofUniqueHom (fun s => ?_) (fun s m => ?_)⟩
      · let βh : Fh ⟶ QhA ⋙ s.right :=
          { app := fun X => eF.hom.app X.as ≫ s.hom.app X.as ≫ s.right.map (eQ.inv.app X.as)
            naturality := fun {X Y} f => by
              obtain ⟨f₀, rfl⟩ := qA.map_surjective f
              have hnatF := eF.hom.naturality f₀
              have hnatS := s.hom.naturality f₀
              have hnatQ := eQ.inv.naturality f₀
              dsimp at hnatF hnatS hnatQ ⊢
              rw [← Category.assoc, hnatF, Category.assoc,
                ← Category.assoc (F.map f₀), hnatS, Category.assoc, Category.assoc,
                ← s.right.map_comp, hnatQ, s.right.map_comp]
              simp [Category.assoc] }
        refine StructuredArrow.homMk (RF.descOfIsLeftKanExtension αh s.right βh) ?_
        ext K
        have hfac := RF.descOfIsLeftKanExtension_fac_app αh s.right βh (qA.obj K)
        have hnat := (RF.descOfIsLeftKanExtension αh s.right βh).naturality (eQ.hom.app K)
        dsimp [α] at hfac hnat ⊢
        simp only [Category.id_comp, Category.assoc]
        rw [hnat, ← Category.assoc (αh.app (qA.obj K)), hfac]
        dsimp [βh]
        change eF.inv.app K ≫ (eF.hom.app K ≫ s.hom.app K ≫ s.right.map (eQ.inv.app K)) ≫
            s.right.map (eQ.hom.app K) = s.hom.app K
        rw [← Category.assoc, Iso.inv_hom_id_app_assoc, Category.assoc, ← s.right.map_comp,
          Iso.inv_hom_id_app, s.right.map_id]
        exact Category.comp_id _
      · ext Z
        let βh : Fh ⟶ QhA ⋙ s.right :=
          { app := fun X => eF.hom.app X.as ≫ s.hom.app X.as ≫ s.right.map (eQ.inv.app X.as)
            naturality := fun {X Y} f => by
              obtain ⟨f₀, rfl⟩ := qA.map_surjective f
              have hnatF := eF.hom.naturality f₀
              have hnatS := s.hom.naturality f₀
              have hnatQ := eQ.inv.naturality f₀
              dsimp at hnatF hnatS hnatQ ⊢
              rw [← Category.assoc, hnatF, Category.assoc,
                ← Category.assoc (F.map f₀), hnatS, Category.assoc, Category.assoc,
                ← s.right.map_comp, hnatQ, s.right.map_comp]
              simp [Category.assoc] }
        have hExt : αh ≫ Functor.whiskerLeft QhA m.right =
            αh ≫ Functor.whiskerLeft QhA (RF.descOfIsLeftKanExtension αh s.right βh) := by
          ext X
          have hm := congrArg (fun t => t.app X.as) m.w
          dsimp [α] at hm
          dsimp
          rw [RF.descOfIsLeftKanExtension_fac_app αh s.right βh X]
          dsimp [βh]
          rw [← cancel_epi (eF.inv.app X.as), Iso.inv_hom_id_app_assoc,
            ← cancel_mono (s.right.map (eQ.hom.app X.as)),
            Category.assoc (s.hom.app X.as), ← s.right.map_comp, Iso.inv_hom_id_app,
            s.right.map_id]
          dsimp
          rw [Category.comp_id, ← hm]
          simp only [Category.id_comp, Category.assoc]
          congr 2
          exact (m.right.naturality (eQ.hom.app X.as)).symm
        have hEq := RF.hom_ext_of_isLeftKanExtension αh _ _ hExt
        exact congrArg (fun t => t.app Z) hEq
    have hDerived : F.HasRightDerivedFunctor W :=
      Functor.HasRightDerivedFunctor.mk' (L := QA) (RF := RF) (α := α)
    refine ⟨hDerived, ?_⟩
    have := hDerived
    let RFstd := F.totalRightDerived QA W
    let ustd := F.totalRightDerivedUnit QA W
    let : RFstd.CommShift ℤ :=
      Functor.IsRightDerivedFunctor.commShift RFstd ustd W ℤ
    -- Step 5: Descend `ustd : F ⟶ QA ⋙ RFstd` to `uh : Fh ⟶ QhA ⋙ RFstd` commuting with shift
    -- and being an isomorphism on `P`.
    let eRF : RF ≅ RFstd := Functor.rightDerivedUnique RF RFstd α ustd W
    let uh : Fh ⟶ QhA ⋙ RFstd := αh ≫ Functor.whiskerLeft QhA eRF.hom
    have huh_iso : ∀ (X : HomotopyCategory A (ComplexShape.up ℤ)), P X → IsIso (uh.app X) := by
      intro X hX
      have := hαh_iso X hX
      dsimp [uh]
      infer_instance
    have huh_w : Functor.whiskerLeft qA uh =
        eF.hom ≫ ustd ≫ Functor.whiskerRight eQ.inv RFstd ≫
          (Functor.associator qA QhA RFstd).hom := by
      ext K
      have hfac : α.app K ≫ eRF.hom.app (QA.obj K) = ustd.app K := by
        simp [eRF]
      dsimp [uh, α] at hfac ⊢
      rw [← cancel_epi (eF.inv.app K), Iso.inv_hom_id_app_assoc,
        ← cancel_mono (RFstd.map (eQ.hom.app K))]
      simp only [Category.comp_id, Category.assoc]
      rw [← RFstd.map_comp, Iso.inv_hom_id_app, RFstd.map_id, Category.comp_id, ← hfac]
      simp only [Category.id_comp, Category.assoc, eRF.hom.naturality]
    have : NatTrans.CommShift eF.hom ℤ := by
      dsimp [eF]
      infer_instance
    have : NatTrans.CommShift eQ.inv ℤ := inferInstance
    have : NatTrans.CommShift ustd ℤ := inferInstance
    have : NatTrans.CommShift (Functor.whiskerLeft qA uh) ℤ := by
      rw [huh_w]
      infer_instance
    have huh_shift : NatTrans.CommShift uh ℤ := by
      refine ⟨fun a => ?_⟩
      ext X
      have hK := NatTrans.congr_app
        (NatTrans.CommShift.shift_comm (τ := Functor.whiskerLeft qA uh) a) X.as
      simp only [Functor.comp_obj, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        NatTrans.comp_app, Functor.commShiftIso_comp_hom_app, Category.assoc] at hK
      have hnat : Fh.map ((qA.commShiftIso a).hom.app X.as) ≫ uh.app (X⟦a⟧) =
          uh.app (qA.obj (X.as⟦a⟧)) ≫ (QhA ⋙ RFstd).map ((qA.commShiftIso a).hom.app X.as) :=
        uh.naturality ((qA.commShiftIso a).hom.app X.as)
      rw [← cancel_epi (Fh.map ((qA.commShiftIso a).hom.app X.as))]
      dsimp
      change Fh.map ((qA.commShiftIso a).hom.app X.as) ≫
          (Fh.commShiftIso a).hom.app (qA.obj X.as) ≫ (uh.app (qA.obj X.as))⟦a⟧' = _
      rw [hK, ← Category.assoc, ← hnat, Category.assoc, Functor.commShiftIso_comp_hom_app]
      rfl
    -- Step 6: Apply `Functor.isTriangulated_of_leftExtension` to `RFstd`, `Fh`, `QhA`, `uh`.
    refine Functor.isTriangulated_of_leftExtension RFstd uh ?_
    intro X Y f
    let X' := eE.inverse.obj X
    let Y' := eE.inverse.obj Y
    let f' : QhA.obj (P.ι.obj X') ⟶ QhA.obj (P.ι.obj Y') :=
      eE.counitIso.hom.app X ≫ f ≫ eE.counitIso.inv.app Y
    let g : P.ι.obj X' ⟶ P.ι.obj Y' :=
      (Equiv.ofBijective QhA.map (hBij (P.ι.obj X') (P.ι.obj Y') Y'.property)).symm f'
    have hg : QhA.map g = f' :=
      (Equiv.ofBijective QhA.map (hBij (P.ι.obj X') (P.ι.obj Y') Y'.property)).apply_symm_apply f'
    obtain ⟨Z, hZ, b, c, hT⟩ :=
      P.distinguished_cocone_triangle g X'.property Y'.property
    refine ⟨Pretriangulated.Triangle.mk g b c, hT,
      huh_iso _ X'.property, huh_iso _ Y'.property, huh_iso _ hZ,
      ⟨Arrow.isoMk (eE.counitIso.app X) (eE.counitIso.app Y) (by simp [hg, f'])⟩⟩
  have := hAdd
  exact ⟨hAdd, hGeneral (CategoryTheory.Sheaf.moduleDirectImage φ)
    (fun K₀ => unbounded_k_injective_replacement D K (ringCatSheaf S) K₀)⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

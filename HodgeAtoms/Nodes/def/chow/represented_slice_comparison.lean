module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.separated
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

theorem isSeparatedDMFiniteType_of_isFiberwiseEquiv {B : Scheme.{u}}
    {𝒳 𝒴 : StackOver B} (e : StackOver.Hom 𝒳 𝒴) (he : e.left.IsFiberwiseEquiv)
    (h𝒳 : IsSeparatedDMFiniteType 𝒳) : IsSeparatedDMFiniteType 𝒴 := by
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack 𝒴 :=
    equivalence_invariance_separated e he h𝒳.2.1
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒴 :=
    equivalence_invariance_finite_type e he h𝒳.2.2
  refine ⟨⟨hFT.1, ?_⟩, hSep, hFT⟩
  obtain ⟨U, p, hpe, hps⟩ := h𝒳.1.exists_etale_atlas
  let eF : 𝒳.X.toSchPseudofunctor ⟶ 𝒴.X.toSchPseudofunctor := e.left
  have heInst : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eF.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨W⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he W
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ eF heInst
  refine ⟨U, p ≫ eF, ?_, ?_⟩
  · refine isRepresentableWith_comp_of_section (HoldsViaSome @Etale) p eF E.inv ?_ E.counit ?_ hpe
    · intro b
      have := heInst ⟨b⟩
      exact ⟨inferInstance, inferInstance⟩
    · intro W
      exact 𝒴.X.isGroupoid W
  · refine isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) p eF E.inv ?_ E.counit ?_ hps
    · intro b
      have := heInst ⟨b⟩
      exact ⟨inferInstance, inferInstance⟩
    · intro W
      exact 𝒴.X.isGroupoid W


theorem ofSlice_ofPresheaf_equiv_schemeStack {B : Scheme.{u}} (U : Over B)
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over B))
    (hF : F = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) :
    ∃ e : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩
        (StackOver.ofSlice F hG hS),
      e.left.IsFiberwiseEquiv := by
  let ptObj {T₀ V : Scheme.{u}} (f : V ⟶ T₀) :
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₀)).obj ⟨op V⟩ := ⟨⟨f⟩⟩
  let seObj {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
      (a : (sliceExtension F).obj ⟨op V⟩) : F.CoGrothendieck := a.1
  let seEq {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
      (a : (sliceExtension F).obj ⟨op V⟩) : (seObj a).base.left = V := a.2
  let seHom {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
      {a b : (sliceExtension F).obj ⟨op V⟩} (f : a ⟶ b) : seObj a ⟶ seObj b := f.1
  let seMap {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      {x y : (sliceExtension F).CoGrothendieck} (k : x ⟶ y) :
      seObj x.fiber ⟶ seObj y.fiber :=
    (sliceExtensionTotalComparison F).map k
  let seMap_vertical {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      {V : Scheme.{u}} {a b : (sliceExtension F).obj ⟨op V⟩} (f : a ⟶ b) :
      seMap ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) = seHom f :=
    sliceExtensionTotalComparison_map_vertical F f
  let sliceExtensionTotalComparison_base_left {B : Scheme.{u}}
      (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      {x y : (sliceExtension F).CoGrothendieck} (k : x ⟶ y) :
      (seMap k).base.left =
        eqToHom (seEq x.fiber) ≫ k.base ≫ eqToHom (seEq y.fiber).symm := by
    have hnat : (seMap k).base.left ≫ eqToHom (seEq y.fiber) =
        eqToHom (seEq x.fiber) ≫ k.base :=
      (sliceExtensionTotalComparisonProjection F).hom.naturality k
    calc (seMap k).base.left
        = (seMap k).base.left ≫ (eqToHom (seEq y.fiber) ≫ eqToHom (seEq y.fiber).symm) := by
          rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = ((seMap k).base.left ≫ eqToHom (seEq y.fiber)) ≫ eqToHom (seEq y.fiber).symm :=
          (Category.assoc _ _ _).symm
      _ = (eqToHom (seEq x.fiber) ≫ k.base) ≫ eqToHom (seEq y.fiber).symm := by rw [hnat]
      _ = eqToHom (seEq x.fiber) ≫ k.base ≫ eqToHom (seEq y.fiber).symm := Category.assoc _ _ _
  subst hF
  let Y := StackOver.ofSlice (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) hG hS
  let x₀ : Y.X.toSchPseudofunctor.obj ⟨op U.left⟩ :=
    SliceExtension.mk (F := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) U.hom ⟨⟨𝟙 U⟩⟩
  let eL : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U.left) ⟶ Y.X.toSchPseudofunctor :=
    projectiveBundlePoint (Y := Y.X) ⟨U.left, x₀⟩
  have heL_hom : ∀ {V : Scheme.{u}} (f : V ⟶ U.left),
      (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).fiber.down.as.left =
        eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))) ≫ f := by
    intro V f
    let k := seMap (Pseudofunctor.CoGrothendieck.cartesianLift x₀ f)
    have hbase := sliceExtensionTotalComparison_base_left
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
      (Pseudofunctor.CoGrothendieck.cartesianLift x₀ f)
    have hfib : (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).fiber.down.as =
        k.base ≫ (seObj x₀).fiber.down.as :=
      Discrete.eq_of_hom k.fiber
    have hx₀_fib : (seObj x₀).fiber.down.as = 𝟙 U := rfl
    have h1 : (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).fiber.down.as.left = k.base.left :=
      (congrArg Over.Hom.left hfib).trans
        ((Over.comp_left k.base (seObj x₀).fiber.down.as).trans
          ((congrArg (k.base.left ≫ ·) (by rw [hx₀_fib]; rfl)).trans (Category.comp_id k.base.left)))
    have h2 : k.base.left = eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))) ≫ f ≫ eqToHom rfl :=
      hbase
    exact h1.trans (h2.trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id f)))
  have hStr : ∀ (V : Scheme.{u}) (a : (schemeStack U.left).toSchPseudofunctor.obj ⟨op V⟩),
      Y.str ((eL.app ⟨op V⟩).toFunctor.obj a) =
        (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver B).str a := by
    intro V a
    rcases a with ⟨⟨f⟩⟩
    have h1 := heL_hom f
    have hw : (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).fiber.down.as.left ≫ U.hom =
        (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).base.hom :=
      (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).fiber.down.as.w
    have hSliceG : ∀ (b : Y.X.toSchPseudofunctor.obj ⟨op V⟩),
        SliceExtension.g b = eqToHom (seEq b).symm ≫ (seObj b).base.hom := by
      intro b; rcases b with ⟨z, hz⟩; cases hz; exact (Category.id_comp z.base.hom).symm
    change SliceExtension.g ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f)) = f ≫ U.hom
    rw [hSliceG, ← hw, h1, Category.assoc, ← Category.assoc (eqToHom _),
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine ⟨StackOver.Hom.mk' eL hStr, ?_⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  have hDiscHom : ∀ {a b : Y.X.toSchPseudofunctor.obj ⟨op V⟩} (m : a ⟶ b),
      eqToHom (seEq a).symm ≫ (seObj a).fiber.down.as.left =
        eqToHom (seEq b).symm ≫ (seObj b).fiber.down.as.left := by
    intro a b m
    have hbase : (seHom m).base.left = eqToHom (seEq a) ≫ 𝟙 V ≫ eqToHom (seEq b).symm := by
      have h1 := sliceExtensionTotalComparison_base_left
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))) V).map m)
      erw [seMap_vertical] at h1
      exact h1
    have hfib : (seObj a).fiber.down.as = (seHom m).base ≫ (seObj b).fiber.down.as :=
      Discrete.eq_of_hom (seHom m).fiber
    have h1 := congrArg (fun k => eqToHom (seEq a).symm ≫ k.left) hfib
    rw [Over.comp_left, hbase, Category.id_comp, ← Category.assoc, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp] at h1
    exact h1
  have hSubY : ∀ {a b : Y.X.toSchPseudofunctor.obj ⟨op V⟩}, Subsingleton (a ⟶ b) := by
    intro a b
    refine ⟨fun m₁ m₂ => SliceExtension.hom_ext ?_⟩
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · apply Over.OverMorphism.ext
      have h1 := sliceExtensionTotalComparison_base_left
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))) V).map m₁)
      have h2 := sliceExtensionTotalComparison_base_left
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))) V).map m₂)
      erw [seMap_vertical] at h1 h2
      exact h1.trans h2.symm
    · apply Subsingleton.elim
  have hFaith : (eL.app ⟨op V⟩).toFunctor.Faithful :=
    ⟨fun {x y} f₁ f₂ _ => by cases f₁; cases f₂; rfl⟩
  have hFull : (eL.app ⟨op V⟩).toFunctor.Full := by
    refine ⟨fun {x y} m => ?_⟩
    rcases x with ⟨⟨f₁⟩⟩
    rcases y with ⟨⟨f₂⟩⟩
    have heq : f₁ = f₂ := by
      have h := hDiscHom m
      change eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f₁))).symm ≫
          (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f₁))).fiber.down.as.left =
        eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f₂))).symm ≫
          (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f₂))).fiber.down.as.left at h
      rw [heL_hom f₁, heL_hom f₂, ← Category.assoc, ← Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp,
        eqToHom_trans, eqToHom_refl, Category.id_comp] at h
      exact h
    subst heq
    exact ⟨𝟙 _, (hSubY).elim _ _⟩
  have hEss : (eL.app ⟨op V⟩).toFunctor.EssSurj := by
    refine ⟨fun b => ?_⟩
    let f : V ⟶ U.left := eqToHom (seEq b).symm ≫ (seObj b).fiber.down.as.left
    let a := (eL.app ⟨op V⟩).toFunctor.obj (ptObj f)
    have hBaseEq : (seObj a).base = (seObj b).base := by
      have h1 : SliceExtension.g a = f ≫ U.hom := hStr V (ptObj f)
      have h2 : SliceExtension.g b = f ≫ U.hom := by
        rcases b with ⟨z, hz⟩; cases hz
        change z.base.hom = (𝟙 z.base.left ≫ z.fiber.down.as.left) ≫ U.hom
        rw [Category.id_comp]
        exact z.fiber.down.as.w.symm
      have hmk1 := congrArg (fun c => (seObj c).base) (SliceExtension.mk_eta a)
      have hmk2 := congrArg (fun c => (seObj c).base) (SliceExtension.mk_eta b)
      change Over.mk (SliceExtension.g a) = (seObj a).base at hmk1
      change Over.mk (SliceExtension.g b) = (seObj b).base at hmk2
      rw [← hmk1, ← hmk2, h1, h2]
    have heqL : ∀ {A₁ A₂ : Over B} (h : A₁ = A₂),
        (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
      rintro A₁ _ rfl; rfl
    have hFibEq : (seObj a).fiber.down.as = eqToHom hBaseEq ≫ (seObj b).fiber.down.as := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, heL_hom f, heqL hBaseEq]
      have hL : eqToHom (congrArg Comma.left hBaseEq) = eqToHom (seEq a) ≫ eqToHom (seEq b).symm :=
        (eqToHom_trans (seEq a) (seEq b).symm).symm
      rw [hL, Category.assoc]
    let mHom : seObj a ⟶ seObj b := ⟨eqToHom hBaseEq, eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ : ULift.{u + 1} (Discrete _))) hFibEq)⟩
    have hmLift : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))).IsHomLift (𝟙 V) mHom := by
      refine IsHomLift.of_fac (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))) _ _ (seEq a) (seEq b) ?_
      change 𝟙 V = eqToHom (seEq a).symm ≫ (eqToHom hBaseEq).left ≫ eqToHom (seEq b)
      rw [heqL hBaseEq, eqToHom_trans, eqToHom_trans, eqToHom_refl]
    have hIso : IsIso (⟨mHom, hmLift⟩ : a ⟶ b) :=
      IsGroupoid.all_isIso (C := Y.X.toSchPseudofunctor.obj ⟨op V⟩) _
    exact ⟨ptObj f, ⟨asIso (⟨mHom, hmLift⟩ : a ⟶ b)⟩⟩
  exact ⟨hFaith, hFull, hEss⟩


end HodgeAtoms.Stack

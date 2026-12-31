module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedInverse
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_roof_common_refinement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.doubleRoofQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_underlying
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_equivalence_of_kernel_cokernel_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

/-- In a bicategory, an isomorphism between two arrows after postcomposition with an arrow having a right inverse up to isomorphism gives an isomorphism of the original arrows. -/
theorem iso_of_comp_iso_of_isIso_comp {B : Type*} [Bicategory B] {X Y Z : B}
    {f g : X ⟶ Y} {e : Y ⟶ Z} {e' : Z ⟶ Y}
    (h : f ≫ e ≅ g ≫ e) (he : e ≫ e' ≅ 𝟙 Y) : Nonempty (f ≅ g) :=
  ⟨(Bicategory.rightUnitor f).symm ≪≫ whiskerLeftIso f he.symm ≪≫ (α_ f e e').symm ≪≫
    whiskerRightIso h e' ≪≫ α_ g e e' ≪≫ whiskerLeftIso g he ≪≫
    Bicategory.rightUnitor g⟩
/-- A modification whose components are isomorphisms is an isomorphism of strong
transformations. -/
theorem iso_of_modification_isIso_app {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{1, 2}}
    {η θ : F ⟶ G} (Γ : Pseudofunctor.StrongTrans.Modification η θ)
    (hΓ : ∀ X, IsIso (Γ.app X)) : Nonempty (η ≅ θ) :=
  ⟨Pseudofunctor.StrongTrans.isoMk (fun X => asIso (Γ.app X)) (fun f => Γ.naturality f)⟩

/-- Cancelling a common left factor whose components are equivalences. -/
theorem iso_of_whiskerLeft_comp_iso_of_app_isEquivalence {B : Type*} [Bicategory B]
    {F G H : B ⥤ᵖ Cat.{1, 2}} {η : F ⟶ G} [∀ a, (η.app a).toFunctor.IsEquivalence]
    {x y : G ⟶ H} (h : Nonempty (η ≫ x ≅ η ≫ y)) : Nonempty (x ≅ y) := by
  obtain ⟨hiso⟩ := h
  obtain ⟨β, ⟨hβη⟩, -⟩ := exists_strongTrans_comp_iso_id_of_app_isEquivalence η
  exact ⟨(Bicategory.leftUnitor x).symm ≪≫ whiskerRightIso hβη.symm x ≪≫ α_ β η x ≪≫
    whiskerLeftIso β hiso ≪≫ (α_ β η y).symm ≪≫ whiskerRightIso hβη y ≪≫ Bicategory.leftUnitor y⟩


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

/-- Given maps of two-term complexes of abelian sheaves to a common target, suppose their composites from a common refinement are homotopic. The quotient pushforward along the second composite is isomorphic to each composite of quotient pushforwards. -/
theorem quotientRefinedLegIso {C : Type 1} [SmallCategory C]
    (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : C, HasWeakSheafify (J.over W) (Type 1)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type 1)]

    {a x y r : Arrow (Sheaf J AddCommGrpCat.{1})}
    {l₁ : x ⟶ a} {l₂ : y ⟶ a} {u₁ : r ⟶ x} {u₂ : r ⟶ y}
    {gu₁ : (PicardStackDiagram.ofArrow J r).Hom (PicardStackDiagram.ofArrow J x)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    {gu₂ : (PicardStackDiagram.ofArrow J r).Hom (PicardStackDiagram.ofArrow J y)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgu₁ : IsAdditiveQuotientPushforward J u₁ gu₁)
    (hgu₂ : IsAdditiveQuotientPushforward J u₂ gu₂)
    {gl₁ : (PicardStackDiagram.ofArrow J x).Hom (PicardStackDiagram.ofArrow J a)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgl₁ : IsAdditiveQuotientPushforward J l₁ gl₁)
    {gl₂ : (PicardStackDiagram.ofArrow J y).Hom (PicardStackDiagram.ofArrow J a)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgl₂ : IsAdditiveQuotientPushforward J l₂ gl₂)

    (kL : r.right ⟶ a.left)
    (hkL₁ : r.hom ≫ kL = (u₁ ≫ l₁).left - (u₂ ≫ l₂).left)
    (hkL₂ : kL ≫ a.hom = (u₁ ≫ l₁).right - (u₂ ≫ l₂).right) :
    let g : abelianQuotientStack J r.left r.right r.hom ⟶
        abelianQuotientStack J a.left a.right a.hom := (additiveQuotientPushforward J (u₂ ≫ l₂)).toStrongTrans
    Nonempty (g ≅ gu₁.toStrongTrans ≫ gl₁.toStrongTrans) ∧
    Nonempty (g ≅ gu₂.toStrongTrans ≫ gl₂.toStrongTrans) := by
  let gL₁ := additiveQuotientPushforward J (u₁ ≫ l₁)
  let gL₂ := additiveQuotientPushforward J (u₂ ≫ l₂)
  have hgL₁ := additiveQuotientPushforward_spec J (u₁ ≫ l₁)
  have hgL₂ := additiveQuotientPushforward_spec J (u₂ ≫ l₂)
  obtain ⟨mL₁, hL₁, -⟩ := IsAdditiveQuotientPushforward.isIsomorphic_comp rfl hgu₁ hgl₁ hgL₁
  obtain ⟨iL₁⟩ := iso_of_modification_isIso_app mL₁ hL₁
  obtain ⟨mL₂, hL₂, -⟩ := IsAdditiveQuotientPushforward.isIsomorphic_comp rfl hgu₂ hgl₂ hgL₂
  obtain ⟨iL₂⟩ := iso_of_modification_isIso_app mL₂ hL₂
  have homL := quotientPicardPushforward_isIsomorphic_of_homotopy J
    (additiveQuotientPushforward _) (additiveQuotientPushforward_spec _) kL hkL₁ hkL₂
  obtain ⟨mL, hL, -⟩ := homL
  obtain ⟨ihL⟩ := iso_of_modification_isIso_app mL hL

  exact ⟨⟨ihL ≪≫ iL₁⟩, ⟨iL₂⟩⟩


/-- Suppose two maps of category-valued pseudofunctors fit into roofs up to isomorphism. If the two roofs admit a common refinement up to isomorphism with a fibrewise equivalence on the left, the two maps are isomorphic. -/
theorem cancelRefinedRoof {B : Type*} [Bicategory B] {X Y R A D : B ⥤ᵖ Cat.{1, 2}}
    (gu₁ : R ⟶ X) (gu₂ : R ⟶ Y) (gl₁ : X ⟶ A) (gl₂ : Y ⟶ A)
    (gr₁ : X ⟶ D) (gr₂ : Y ⟶ D) (gL₂ : R ⟶ A) (gR₂ : R ⟶ D)
    (c₁ c₂ : A ⟶ D)
    (hc₁ : Nonempty (gl₁ ≫ c₁ ≅ gr₁)) (hc₂ : Nonempty (gl₂ ≫ c₂ ≅ gr₂))
    (hL : Nonempty (gL₂ ≅ gu₁ ≫ gl₁) ∧ Nonempty (gL₂ ≅ gu₂ ≫ gl₂))
    (hR : Nonempty (gR₂ ≅ gu₁ ≫ gr₁) ∧ Nonempty (gR₂ ≅ gu₂ ≫ gr₂))
    (he : ∀ X, (gL₂.app X).toFunctor.IsEquivalence) :
    Nonempty (c₁ ≅ c₂) := by
  obtain ⟨⟨iL₁⟩, ⟨iL₂⟩⟩ := hL
  obtain ⟨⟨iR₁⟩, ⟨iR₂⟩⟩ := hR
  obtain ⟨ic₁⟩ := hc₁
  obtain ⟨ic₂⟩ := hc₂

  have hkey : gL₂ ≫ c₁ ≅ gL₂ ≫ c₂ :=
    whiskerRightIso iL₁ _ ≪≫
    (α_ gu₁ gl₁ _ ) ≪≫
    whiskerLeftIso gu₁ ic₁ ≪≫
    iR₁.symm ≪≫ iR₂ ≪≫
    whiskerLeftIso gu₂ ic₂.symm ≪≫
    (α_ gu₂ gl₂ _).symm ≪≫ whiskerRightIso iL₂.symm _

  exact iso_of_whiskerLeft_comp_iso_of_app_isEquivalence (η := gL₂) ⟨hkey⟩

/-- Two roofs of two-term complexes of abelian sheaves with quasi-isomorphisms as left legs represent the same derived morphism. Then any two maps of their quotient stacks realizing these roofs by additive pushforwards are isomorphic. -/
theorem quotientRoofComparisonIso {C : Type 1} [SmallCategory C]
    (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : C, HasWeakSheafify (J.over W) (Type 1)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{2} (Sheaf J AddCommGrpCat.{1})]
    {a b x y : Arrow (Sheaf J AddCommGrpCat.{1})}
    (l₁ : x ⟶ a) (r₁ : x ⟶ b) (l₂ : y ⟶ a) (r₂ : y ⟶ b)
    (hl₁' : IsIso (DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map l₁)))
    (hl₂' : IsIso (DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map l₂)))
    (hclass : inv (DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map l₁)) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map r₁) =
      inv (DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map l₂)) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctor _ 0).map r₂))
    {gl₁ : (PicardStackDiagram.ofArrow J x).Hom (PicardStackDiagram.ofArrow J a)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgl₁ : IsAdditiveQuotientPushforward J l₁ gl₁)
    {gr₁ : (PicardStackDiagram.ofArrow J x).Hom (PicardStackDiagram.ofArrow J b)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgr₁ : IsAdditiveQuotientPushforward J r₁ gr₁)
    {gl₂ : (PicardStackDiagram.ofArrow J y).Hom (PicardStackDiagram.ofArrow J a)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgl₂ : IsAdditiveQuotientPushforward J l₂ gl₂)
    {gr₂ : (PicardStackDiagram.ofArrow J y).Hom (PicardStackDiagram.ofArrow J b)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    (hgr₂ : IsAdditiveQuotientPushforward J r₂ gr₂)
    (c₁ c₂ : abelianQuotientStack J a.left a.right a.hom ⟶ abelianQuotientStack J b.left b.right b.hom)
    (hc₁ : Nonempty (gl₁.toStrongTrans ≫ c₁ ≅ gr₁.toStrongTrans))
    (hc₂ : Nonempty (gl₂.toStrongTrans ≫ c₂ ≅ gr₂.toStrongTrans)) :
    Nonempty (c₁ ≅ c₂) := by
  obtain ⟨r, u₁, u₂, hu₂l₂, ⟨kL, hkL₁, hkL₂⟩, ⟨kR, hkR₁, hkR₂⟩⟩ :=
    exists_common_refinement_of_two_roofs _ _ _ _ _ _ _ _ hl₁' hl₂' hclass

  have hgu₁ := additiveQuotientPushforward_spec J u₁
  have hgu₂ := additiveQuotientPushforward_spec J u₂
  have hL := quotientRefinedLegIso J hgu₁ hgu₂ hgl₁ hgl₂ kL hkL₁ hkL₂
  have hR := quotientRefinedLegIso J hgu₁ hgu₂ hgr₁ hgr₂ kR hkR₁ hkR₂
  let gL₂ := additiveQuotientPushforward J (u₂ ≫ l₂)
  have hgL₂ := additiveQuotientPushforward_spec J (u₂ ≫ l₂)
  obtain ⟨hk, hc⟩ := double_kernel_cokernel_of_isIso (u₂ ≫ l₂) hu₂l₂
  have he := additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso J _ hk hc _ hgL₂

  exact cancelRefinedRoof (additiveQuotientPushforward J u₁).toStrongTrans
    (additiveQuotientPushforward J u₂).toStrongTrans gl₁.toStrongTrans gl₂.toStrongTrans
    gr₁.toStrongTrans gr₂.toStrongTrans gL₂.toStrongTrans
    (additiveQuotientPushforward J (u₂ ≫ r₂)).toStrongTrans c₁ c₂ hc₁ hc₂ hL hR he.app_isEquivalence

/-- Two comparisons representing the same derived map on a slice are isomorphic. -/
theorem isDerivedQuotientSlice_unique_iso {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify (J.over q) AddCommGrpCat.{1}]
    [(J.over q).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over q)))]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    (a : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q))))
    (φ : (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0 ⋙
        DerivedCategory.Q).obj a ⟶
      (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0 ⋙
        DerivedCategory.Q).obj ((SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d))
    {c₁ c₂ : let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
      let v := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj a
      abelianQuotientStack (J.over q) v.left v.right v.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)}
    (h₁ : IsDerivedQuotientSlice O q d a φ c₁) (h₂ : IsDerivedQuotientSlice O q d a φ c₂) :
    Nonempty (c₁ ≅ c₂) := by
  let _ : HasDerivedCategory.{2} (Sheaf (J.over q) AddCommGrpCat.{1}) :=
    HasDerivedCategory.standard (Sheaf (J.over q) AddCommGrpCat.{1})
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{1} (ringCatSheaf (O.over q))) :=
    TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf
  obtain ⟨roof₁, l₁, r₁, gl₁, gr₁, hl₁, hφ₁, hgl₁, hgr₁, hc₁⟩ := h₁.exists_roof
  obtain ⟨roof₂, l₂, r₂, gl₂, gr₂, hl₂, hφ₂, hgl₂, hgr₂, hc₂⟩ := h₂.exists_roof

  let W := SheafOfModules.toSheaf.{1} (ringCatSheaf (O.over q))
  let D := cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0
  let E := cochainDoubleFunctor (Sheaf (J.over q) AddCommGrpCat.{1}) 0
  let I : W.mapArrow ⋙ E ⋙ DerivedCategory.Q ≅
      (D ⋙ DerivedCategory.Q) ⋙ W.mapDerivedCategory :=
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (HodgeAtoms.cochainDoubleFunctorMapComplexIso W 0) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D W.mapDerivedCategoryFactors.symm ≪≫
    (Functor.associator _ _ _).symm
  have leg {x} (l : x ⟶ a) (r : x ⟶ (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d)
      (hl : IsIso ((D ⋙ DerivedCategory.Q).map l))
      (hr : (D ⋙ DerivedCategory.Q).map l ≫ φ = (D ⋙ DerivedCategory.Q).map r) :
      letI : IsIso (DerivedCategory.Q.map (E.map (W.mapArrow.map l))) := by
        exact (NatIso.isIso_map_iff I l).mpr (by change IsIso (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l)); infer_instance)
      inv (DerivedCategory.Q.map (E.map (W.mapArrow.map l))) ≫ DerivedCategory.Q.map (E.map (W.mapArrow.map r)) =
        I.hom.app a ≫ W.mapDerivedCategory.map φ ≫ I.inv.app _ := by

    have hi : IsIso (DerivedCategory.Q.map (E.map (W.mapArrow.map l))) :=
      (NatIso.isIso_map_iff I l).mpr (by change IsIso (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l)); infer_instance)
    rw [IsIso.inv_comp_eq, ← Category.assoc]
    change _ = ((W.mapArrow ⋙ E ⋙ DerivedCategory.Q).map l ≫ I.hom.app a) ≫ _
    rw [I.hom.naturality, Category.assoc, ← Category.assoc _ (W.mapDerivedCategory.map φ)]
    change _ = I.hom.app x ≫ (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l) ≫ _) ≫ _
    rw [← Functor.map_comp, hr, ← Category.assoc, ← show _ = I.hom.app x ≫ W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map r) from I.hom.naturality r, Category.assoc, I.hom_inv_id_app, Category.comp_id]
    rfl
  have hl₁' := (NatIso.isIso_map_iff I l₁).mpr (by change IsIso (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l₁)); exact W.mapDerivedCategory.map_isIso _)
  have hl₂' := (NatIso.isIso_map_iff I l₂).mpr (by change IsIso (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l₂)); exact W.mapDerivedCategory.map_isIso _)
  have hclass := (leg l₁ r₁ hl₁ hφ₁).trans (leg l₂ r₂ hl₂ hφ₂).symm
  have hcc : Nonempty (c₁ ≫ abelianQuotientStackSliceRestriction J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).left
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).right
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).hom q ≅
      c₂ ≫ abelianQuotientStackSliceRestriction J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).left
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).right
        ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).hom q) :=
    quotientRoofComparisonIso (J.over q) (W.mapArrow.map l₁) (W.mapArrow.map r₁)
      (W.mapArrow.map l₂) (W.mapArrow.map r₂) hl₁' hl₂' hclass hgl₁ hgr₁ hgl₂ hgr₂ _ _ hc₁ hc₂
  have : ∀ X, ((abelianQuotientStackSliceRestriction J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).left
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).right
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).hom q).app X).toFunctor.IsEquivalence :=
    fun X => abelianQuotientStackSliceRestriction_app_isEquivalence J _ _ _ q X.as.unop
  obtain ⟨β, -, ⟨hβ⟩⟩ := exists_strongTrans_comp_iso_id_of_app_isEquivalence
    (abelianQuotientStackSliceRestriction J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).left
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).right
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d).hom q)
  exact iso_of_comp_iso_of_isIso_comp hcc.some hβ

end HodgeAtoms.Stack.CotangentLocal

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

/-- The map from the fibre product over `N` of the two pulled-back normal fibres `N ×_X F₁` and
`N ×_X F₂` to `F₁ ×_X F₂`, with its 2-cell written out so that its components can be computed. -/
private def normalOverlapMap {N X F₁ F₂ : SchPseudofunctor.{0}} (π : N ⟶ X) (c₁ : F₁ ⟶ X) (c₂ : F₂ ⟶ X) :
    TauCeti.Stack.twoFiberProduct.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂) ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0} c₁ c₂ :=
  let P₁ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂)
  let P₂ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂)
  twoFibreProductLift.{0, 1} c₁ c₂ (P₁ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π c₁)
    (P₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π c₂)
    (Bicategory.associator _ _ _ ≪≫ whiskerLeftIso P₁ (twoFibreProductComm.{0, 1} π c₁).symm ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso (twoFibreProductComm.{0, 1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂)) π ≪≫
      Bicategory.associator _ _ _ ≪≫ whiskerLeftIso P₂ (twoFibreProductComm.{0, 1} π c₂) ≪≫
      (Bicategory.associator _ _ _).symm)

/-- The structure isomorphism of the image of `ρ` under `normalOverlapMap`. -/
private theorem normalOverlapMap_iso_hom {N X F₁ F₂ : SchPseudofunctor.{0}} (π : N ⟶ X) (c₁ : F₁ ⟶ X)
    (c₂ : F₂ ⟶ X) (b : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (ρ : (TauCeti.Stack.twoFiberProduct.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂)).obj b) :
    (((normalOverlapMap π c₁ c₂).app b).toFunctor.obj ρ).iso.hom =
      ρ.fst.iso.inv ≫ (π.app b).toFunctor.map ρ.iso.hom ≫ ρ.snd.iso.hom := by
  change 𝟙 _ ≫ ρ.fst.iso.inv ≫ 𝟙 _ ≫ (π.app b).toFunctor.map ρ.iso.hom ≫ 𝟙 _ ≫
    ρ.snd.iso.hom ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The restriction map `N ×_X G ⟶ N ×_X F` along `f : G ⟶ F`, for arbitrary pseudofunctors. For scheme
stacks it is `normalFibreRestriction` by `rfl`; the general form keeps unification cheap. -/
private def fibreRestrict {N X F G : SchPseudofunctor.{0}} (π : N ⟶ X) (u : F ⟶ X) (w : G ⟶ X)
    (f : G ⟶ F) (cell : f ≫ u ≅ w) :
    TauCeti.Stack.twoFiberProduct.{1, 0} π w ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} π u :=
  twoFibreProductLift.{0, 1} π u (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π w)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w ≫ f)
    (twoFibreProductComm.{0, 1} π w ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w) cell.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w) f u).symm)

/-- The structure isomorphism of the image of `q` under `fibreRestrict`. -/
private theorem fibreRestrict_iso_hom {N X F G : SchPseudofunctor.{0}} (π : N ⟶ X) (u : F ⟶ X)
    (w : G ⟶ X) (f : G ⟶ F) (cell : f ≫ u ≅ w) (b : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (q : (TauCeti.Stack.twoFiberProduct.{1, 0} π w).obj b) :
    (((fibreRestrict π u w f cell).app b).toFunctor.obj q).iso.hom =
      q.iso.hom ≫ (cell.inv.as.app b).toNatTrans.app q.snd := by
  change q.iso.hom ≫ (cell.inv.as.app b).toNatTrans.app q.snd ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- Two objects of categorical pullbacks built from a common lift are isomorphic to two given
objects, when the lift is compatible with the structure isomorphisms. -/
private theorem categoricalPullback_overlap_iso {A B₁ B₂ C : Type*} [Category A] [Category B₁] [Category B₂]
    [Category C] {P : A ⥤ C} {G₁ : B₁ ⥤ C} {G₂ : B₂ ⥤ C}
    (r₁ s₁ : CategoricalPullback P G₁) (r₂ s₂ : CategoricalPullback P G₂)
    {v₁ : B₁} {v₂ : B₂} (y : G₁.obj v₁ ⟶ G₂.obj v₂)
    (lam₁ : v₁ ≅ s₁.snd) (lam₂ : v₂ ≅ s₂.snd) (k₁ : v₁ ≅ r₁.snd) (k₂ : v₂ ≅ r₂.snd)
    (eps : s₁.fst ≅ s₂.fst) (h₁ : r₁.fst ≅ s₁.fst) (h₂ : r₂.fst ≅ s₁.fst)
    (hw : G₁.map lam₁.hom ≫ s₁.iso.inv ≫ P.map eps.hom ≫ s₂.iso.hom = y ≫ G₂.map lam₂.hom)
    (hr₁ : r₁.iso.hom = P.map h₁.hom ≫ s₁.iso.hom ≫ G₁.map lam₁.inv ≫ G₁.map k₁.hom)
    (hr₂ : r₂.iso.hom = P.map h₂.hom ≫ s₁.iso.hom ≫ G₁.map lam₁.inv ≫ y ≫ G₂.map k₂.hom) :
    Nonempty (r₁ ≅ s₁) ∧ Nonempty (r₂ ≅ s₂) := by
  refine ⟨⟨CategoricalPullback.mkIso h₁ (k₁.symm ≪≫ lam₁) ?_⟩,
    ⟨CategoricalPullback.mkIso (h₂ ≪≫ eps) (k₂.symm ≪≫ lam₂) ?_⟩⟩
  · rw [hr₁]
    simp [← CategoryTheory.Functor.map_comp]
  · rw [hr₂]
    have hw' : y ≫ G₂.map lam₂.hom = G₁.map lam₁.hom ≫ s₁.iso.inv ≫ P.map eps.hom ≫ s₂.iso.hom :=
      hw.symm
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc G₂, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hw',
      ← CategoryTheory.Functor.map_comp_assoc G₁, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_assoc]

/-- A point of `G` lifting the image of `ρ` gives a point of `N ×_X G` whose two
restrictions are the two components of `ρ`. -/
private theorem exists_normalFibre_point {N X F₁ F₂ G : SchPseudofunctor.{0}} (π : N ⟶ X)
    (c₁ : F₁ ⟶ X) (c₂ : F₂ ⟶ X) (a : G ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} c₁ c₂)
    (f₁ : G ⟶ F₁) (f₂ : G ⟶ F₂)
    (k₁ : a ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁ c₂ ≅ f₁)
    (k₂ : a ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} c₁ c₂ ≅ f₂)
    (b : LocallyDiscrete Scheme.{0}ᵒᵖ) (m : G.obj b)
    (ρ : (TauCeti.Stack.twoFiberProduct.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₁)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π c₂)).obj b)
    (lam : (a.app b).toFunctor.obj m ≅ ((normalOverlapMap π c₁ c₂).app b).toFunctor.obj ρ) :
    ∃ n : (TauCeti.Stack.twoFiberProduct.{1, 0} π
        ((a ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁ c₂) ≫ c₁)).obj b,
      Nonempty (((fibreRestrict π c₁ _ f₁ (whiskerRightIso k₁.symm c₁)).app b).toFunctor.obj n
        ≅ ρ.fst) ∧
      Nonempty (((fibreRestrict π c₂ _ f₂ (whiskerRightIso k₂.symm c₂ ≪≫
        Bicategory.associator _ _ _ ≪≫ whiskerLeftIso a (twoFibreProductComm.{0, 1} c₁ c₂).symm ≪≫
        (Bicategory.associator _ _ _).symm)).app b).toFunctor.obj n ≅ ρ.snd) := by
  let lam₁ := ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁ c₂).app b).toFunctor.mapIso lam
  let lam₂ := ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} c₁ c₂).app b).toFunctor.mapIso lam
  let n : (TauCeti.Stack.twoFiberProduct.{1, 0} π
      ((a ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁ c₂) ≫ c₁)).obj b :=
    ⟨ρ.fst.fst, m, ρ.fst.iso ≪≫ (c₁.app b).toFunctor.mapIso lam₁.symm⟩
  have hk : ∀ {F' : SchPseudofunctor.{0}} {g h : G ⟶ F'} (k : g ≅ h),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k b)).app m).hom =
        (k.hom.as.app b).toNatTrans.app m := by
    intro F' g h k
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k b)).hom).app m = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hc₁ : ((whiskerRightIso k₁.symm c₁).inv.as.app b).toNatTrans.app m =
      (c₁.app b).toFunctor.map ((k₁.hom.as.app b).toNatTrans.app m) := rfl
  have hc₂ : ((whiskerRightIso k₂.symm c₂ ≪≫
        Bicategory.associator _ _ _ ≪≫ whiskerLeftIso a (twoFibreProductComm.{0, 1} c₁ c₂).symm ≪≫
        (Bicategory.associator _ _ _).symm).inv.as.app b).toNatTrans.app m =
      ((a.app b).toFunctor.obj m).iso.hom ≫
        (c₂.app b).toFunctor.map ((k₂.hom.as.app b).toNatTrans.app m) := by
    change (((𝟙 _ ≫ ((a.app b).toFunctor.obj m).iso.hom) ≫ 𝟙 _) ≫
        ((whiskerRightIso k₂.symm c₂).inv.as.app b).toNatTrans.app m) = _
    erw [Category.id_comp, Category.comp_id]
    rfl
  have hw : (c₁.app b).toFunctor.map lam₁.hom ≫ ρ.fst.iso.inv ≫ (π.app b).toFunctor.map ρ.iso.hom ≫
      ρ.snd.iso.hom = ((a.app b).toFunctor.obj m).iso.hom ≫ (c₂.app b).toFunctor.map lam₂.hom := by
    have h := lam.hom.w
    rw [normalOverlapMap_iso_hom] at h
    exact h
  refine ⟨n, categoricalPullback_overlap_iso (P := (π.app b).toFunctor)
    (G₁ := (c₁.app b).toFunctor) (G₂ := (c₂.app b).toFunctor) _ ρ.fst _ ρ.snd
    ((a.app b).toFunctor.obj m).iso.hom lam₁ lam₂
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k₁ b)).app m)
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k₂ b)).app m)
    ρ.iso (Iso.refl _) (Iso.refl _) hw ?_ ?_⟩
  · rw [hk k₁]
    refine (fibreRestrict_iso_hom π c₁ _ f₁ _ b n).trans ?_
    refine (congrArg (n.iso.hom ≫ ·) hc₁).trans ?_
    change (ρ.fst.iso.hom ≫ (c₁.app b).toFunctor.map lam₁.inv) ≫
      (c₁.app b).toFunctor.map ((k₁.hom.as.app b).toNatTrans.app m) =
      (π.app b).toFunctor.map (𝟙 _) ≫ ρ.fst.iso.hom ≫ (c₁.app b).toFunctor.map lam₁.inv ≫
        (c₁.app b).toFunctor.map ((k₁.hom.as.app b).toNatTrans.app m)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  · rw [hk k₂]
    refine (fibreRestrict_iso_hom π c₂ _ f₂ _ b n).trans ?_
    refine (congrArg (n.iso.hom ≫ ·) hc₂).trans ?_
    change (ρ.fst.iso.hom ≫ (c₁.app b).toFunctor.map lam₁.inv) ≫
      ((a.app b).toFunctor.obj m).iso.hom ≫
        (c₂.app b).toFunctor.map ((k₂.hom.as.app b).toNatTrans.app m) =
      (π.app b).toFunctor.map (𝟙 _) ≫ ρ.fst.iso.hom ≫ (c₁.app b).toFunctor.map lam₁.inv ≫
        ((a.app b).toFunctor.obj m).iso.hom ≫
          (c₂.app b).toFunctor.map ((k₂.hom.as.app b).toNatTrans.app m)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

set_option cleanup.letToHave false in
/-- Compatibility of the closed substacks attached to two relative embedding charts
on their overlap over the normal stack: the saturated images of the two local
inclusions agree after pullback to the common fibre product over the normal stack. -/
theorem intrinsicConeEffectiveDescentCompat {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p pX)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (hX : IsDeligneMumford X)
    (hOverlap :
      ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localInclusions.j b.chart).φ
          (coneNormalOver chartModel.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localInclusions.j c.chart).φ
          (coneNormalOver chartModel.projection c)))
    (c₁ c₂ : RelativeConeEmbeddingChart p)
    (D₁ : ClosedSubstack (twoFibreProductStack chartModel.projection c₁.toSource))
    (D₂ : ClosedSubstack (twoFibreProductStack chartModel.projection c₂.toSource))
    (hD₁ : D₁.objects = saturatedImage (localInclusions.j c₁).φ)
    (hD₂ : D₂.objects = saturatedImage (localInclusions.j c₂).φ) :
    inverseImage (TauCeti.Stack.twoFiberProduct.fst
      (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c₁.toSource)
      (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c₂.toSource)) D₁.objects =
    inverseImage (TauCeti.Stack.twoFiberProduct.snd
      (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c₁.toSource)
      (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c₂.toSource)) D₂.objects := by
  obtain ⟨W, a, haEt, haSurj⟩ := (dmStackFibreProduct_isDeligneMumford c₁.toSource c₂.toSource
    (schemeStack_isDeligneMumford _) hX (schemeStack_isDeligneMumford _)).exists_etale_atlas
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁.toSource c₂.toSource) :=
    isRepresentableEtale_twoFiberProduct_fst c₂.etale (schemeStack c₁.U).isGroupoid c₁.toSource
  have hsndEt : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} c₁.toSource c₂.toSource) :=
    isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.swapCompFst c₁.toSource c₂.toSource)
      (IsRepresentableWith.comp_equivalence
        (TauCeti.Stack.twoFiberProduct.swap c₁.toSource c₂.toSource).equivalenceOfIsEquivalence
        (isRepresentableEtale_twoFiberProduct_fst c₁.etale (schemeStack c₂.U).isGroupoid c₂.toSource))
  obtain ⟨f₁, h₁, -⟩ := schemeStackHom_representation
    (a ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁.toSource c₂.toSource)
  obtain ⟨f₂, h₂, -⟩ := schemeStackHom_representation
    (a ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} c₁.toSource c₂.toSource)
  have hf₁ : Etale f₁ := etale_of_isRepresentableWith_etale_schemeStackMap _
    (h₁ ▸ compositionRepresentableEtale a _ haEt hfstEt)
  have hf₂ : Etale f₂ := etale_of_isRepresentableWith_etale_schemeStackMap _
    (h₂ ▸ compositionRepresentableEtale a _ haEt hsndEt)
  let t₁ : (schemeStack c₁.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c₁.toSource
  let t₂ : (schemeStack c₂.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c₂.toSource
  let g₁ : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack c₁.U).toSchPseudofunctor :=
    schemeStackMap f₁
  let g₂ : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack c₂.U).toSchPseudofunctor :=
    schemeStackMap f₂
  let a' : (schemeStack W).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} t₁ t₂ := a
  let k₁ : a' ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} t₁ t₂ ≅ g₁ := eqToIso h₁
  let k₂ : a' ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} t₁ t₂ ≅ g₂ := eqToIso h₂
  let w : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (a' ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} t₁ t₂) ≫ t₁
  let ho₁ : g₁ ≫ t₁ ≅ w := whiskerRightIso k₁.symm t₁
  let ho₂ : g₂ ≫ t₂ ≅ w := whiskerRightIso k₂.symm t₂ ≪≫
    Bicategory.associator _ _ _ ≪≫ whiskerLeftIso a' (twoFibreProductComm.{0, 1} t₁ t₂).symm ≪≫
    (Bicategory.associator _ _ _).symm
  let b₁ : RelativeConeChartLift (p := p) w := ⟨c₁, f₁, hf₁, ho₁⟩
  let b₂ : RelativeConeChartLift (p := p) w := ⟨c₂, f₂, hf₂, ho₂⟩
  have hsat := hOverlap b₁ b₂
  have hover : inverseImage (coneNormalOver chartModel.projection b₁)
        (saturatedImage (localInclusions.j c₁).φ) =
      inverseImage (coneNormalOver chartModel.projection b₂)
        (saturatedImage (localInclusions.j c₂).φ) :=
    (inverseImage_eq_saturatedImage_snd _ _).trans
      (hsat.trans (inverseImage_eq_saturatedImage_snd _ _).symm)
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨haEt.1, haEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := haEt.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, (inferInstance : Smooth (yoneda.preimage (π.a ≫ R.toBase)))⟩
  have iso₁ : D₁.objects.IsClosedUnderIsomorphisms := D₁.isClosedUnderIsomorphisms
  have iso₂ : D₂.objects.IsClosedUnderIsomorphisms := D₂.isClosedUnderIsomorphisms
  have map₁ : D₁.objects.IsClosedUnderMapObj := D₁.isClosedUnderMapObj
  have map₂ : D₂.objects.IsClosedUnderMapObj := D₂.isClosedUnderMapObj
  rw [← hD₁, ← hD₂] at hover
  have hr₁ : coneNormalOver chartModel.projection b₁ =
      fibreRestrict chartModel.projection t₁ w g₁ ho₁ := rfl
  have hr₂ : coneNormalOver chartModel.projection b₂ =
      fibreRestrict chartModel.projection t₂ w g₂ ho₂ := rfl
  rw [hr₁, hr₂] at hover
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext ⟨⟨T⟩⟩ ω
  apply propext
  obtain ⟨R, q, s, lift0, hqEt, hqSurj⟩ := StacksBridge.atlasLift_exists
    (𝒳 := ⟨twoFibreProductStack c₁.toSource c₂.toSource,
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₁.toSource c₂.toSource ≫ c₁.toSource) ≫ pX⟩)
    ⟨W, a, hsm, haSurj⟩
    (((normalOverlapMap chartModel.projection c₁.toSource c₂.toSource).app ⟨op T⟩).toFunctor.obj ω)
  have ν := (Cat.Hom.toNatIso ((normalOverlapMap chartModel.projection c₁.toSource
    c₂.toSource).naturality q.op.toLoc)).app ω
  obtain ⟨n, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_normalFibre_point chartModel.projection t₁ t₂
    a' g₁ g₂ k₁ k₂ ⟨op R⟩ (ULift.up (Discrete.mk s)) _ (lift0 ≪≫ ν.symm)
  have hn := iff_of_eq (congrArg (fun P => P.prop ⟨op R⟩ n) hover)
  have e₁ := ((D₁.objects.prop ⟨op R⟩).prop_iff_of_iso i₁)
  have e₂ := ((D₂.objects.prop ⟨op R⟩).prop_iff_of_iso i₂)
  constructor
  · intro h
    have h' := e₂.mp (hn.mp (e₁.mpr (D₁.objects.map_obj h q.op.toLoc)))
    rw [hD₂] at h'
    have := intrinsicConeEffectiveDescentSatDescent chartModel localInclusions c₂ T ω.snd R q
      hqEt hqSurj h'
    rw [← hD₂] at this
    exact this
  · intro h
    have h' := e₁.mp (hn.mpr (e₂.mpr (D₂.objects.map_obj h q.op.toLoc)))
    rw [hD₁] at h'
    have := intrinsicConeEffectiveDescentSatDescent chartModel localInclusions c₁ T ω.fst R q
      hqEt hqSurj h'
    rw [← hD₁] at this
    exact this


end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma thinOfPresheaf {F : SchemePresheaf.{u}} (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b} (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton (x.down ⟶ y.down))) f g

set_option backward.isDefEq.respectTransparency false in
private lemma isRepresentableWith_of_iso {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G}
    (e : f₁ ≅ f₂) {P : BaseHomProperty.{u}} (h₂ : IsRepresentableWith P f₂) :
    IsRepresentableWith P f₁ := by
  refine ⟨h₂.1, h₂.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := h₂.2.2 T t
  let eApp (b : Scheme.{u}ᵒᵖ) :=
    Cat.Hom.toNatIso (Iso.mk (e.hom.as.app ⟨b⟩) (e.inv.as.app ⟨b⟩)
      (congrArg (fun m => m.as.app ⟨b⟩) e.hom_inv_id)
      (congrArg (fun m => m.as.app ⟨b⟩) e.inv_hom_id))
  let Φ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x => ⟨x.fst, x.snd, (eApp b).app x.fst ≪≫ x.iso⟩
      map := fun {x y} k =>
        ⟨k.fst, k.snd, by
          change (f₁.app ⟨b⟩).toFunctor.map k.fst ≫ ((eApp b).hom.app y.fst ≫ y.iso.hom) =
            ((eApp b).hom.app x.fst ≫ x.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map k.snd
          rw [← Category.assoc, (eApp b).hom.naturality k.fst, Category.assoc, Category.assoc, k.w]⟩
      map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
  let Ψ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x => ⟨x.fst, x.snd, ((eApp b).app x.fst).symm ≪≫ x.iso⟩
      map := fun {x y} k =>
        ⟨k.fst, k.snd, by
          change (f₂.app ⟨b⟩).toFunctor.map k.fst ≫ ((eApp b).inv.app y.fst ≫ y.iso.hom) =
            ((eApp b).inv.app x.fst ≫ x.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map k.snd
          rw [← Category.assoc, (eApp b).inv.naturality k.fst, Category.assoc, Category.assoc, k.w]⟩
      map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
  have hΦ : ∀ b, (Φ b).IsEquivalence := fun b =>
    Functor.IsEquivalence.mk' (Ψ b)
      (NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp only [Φ, Ψ, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Functor.id_obj, Functor.comp_obj]
        rw [(f₂.app ⟨b⟩).toFunctor.map_id, (t.app ⟨b⟩).toFunctor.map_id, Category.id_comp,
          Category.comp_id, Iso.inv_hom_id_assoc])) (fun _ => CategoricalPullback.hom_ext
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
      (NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp only [Φ, Ψ, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Functor.id_obj, Functor.comp_obj]
        rw [(f₁.app ⟨b⟩).toFunctor.map_id, (t.app ⟨b⟩).toFunctor.map_id, Category.id_comp,
          Category.comp_id, Iso.hom_inv_id_assoc])) (fun _ => CategoricalPullback.hom_ext
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ t u ⋙ Φ b' ≅
        Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t u := by
    intro b b' u
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f₁ t u ((Φ b).obj x)
      have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f₂ t u x
      have hnat := congrArg (fun η => η.toNatTrans.app x.fst) (e.hom.as.naturality u.toLoc)
      dsimp only [Functor.comp_obj, Φ, Iso.refl_hom, Iso.trans_hom]
      rw [(f₁.app ⟨b'⟩).toFunctor.map_id, (t.app ⟨b'⟩).toFunctor.map_id,
        Category.id_comp, Category.comp_id]
      erw [h1, h2]
      dsimp only [Φ, Iso.trans_hom]
      have hmid : (f₁.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map u.toLoc).toFunctor.map ((e.hom.as.app ⟨b⟩).toNatTrans.app x.fst) =
        (e.hom.as.app ⟨b'⟩).toNatTrans.app ((F.map u.toLoc).toFunctor.obj x.fst) ≫
          (f₂.naturality u.toLoc).hom.toNatTrans.app x.fst := hnat.symm
      rw [(G.map u.toLoc).toFunctor.map_comp, ← Category.assoc, ← Category.assoc]
      exact (congrArg (fun k =>
          (k ≫ (G.map u.toLoc).toFunctor.map x.iso.hom) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd) hmid).trans
        (by simp only [Category.assoc]; rfl))) (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  let R' : SpaceRep f₁ t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ Φ b
      isEquivalence := fun b => by
        let := R.isEquivalence b
        let := hΦ b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hNat u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x; rfl
  exact ⟨R', htoBase.symm ▸ hR⟩

/-- From an equivalence of the first projection of a base change, a lift of the chart through
`j` with étale representability: if the first projection of the 2-fibre product of `U.v` and
`j` is an equivalence on every fibre and the second projection is representable étale, then
`U.v` factors through `j` by an étale representable map. No groupoid or stack hypothesis on
`Y` or `V` is needed: the chart's representability supplies groupoid fibres for `Y`, and the
assumed representability of the second projection supplies them for `V`. -/
@[blueprint "etale_object_factor_open_immersion_lift_etale"]
theorem liftEtale_of_baseChange_equivalence
    {Y V : SchPseudofunctor.{u}}
    (j : V.StrongTrans Y)
    (U : AlgebraicSpaceEtaleObject Y)
    (hπ1eq : ∀ T : Scheme.{u},
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.v j).app (.mk (op T))).toFunctor.IsEquivalence)
    (hπ2etale : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.v j)) :
    ∃ (v' : (ofAlgSpace U.V).toSchPseudofunctor.StrongTrans V)
      (hIso : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ Y) _
        (Pseudofunctor.StrongTrans.vcomp v' j) U.v),
      IsRepresentableWith (HoldsViaSome @Etale) v' ∧
        IsRepresentableWith (HoldsViaSome @Etale)
          (Pseudofunctor.StrongTrans.vcomp v' j) := by
  let A : SchPseudofunctor.{u} := (ofAlgSpace U.V).toSchPseudofunctor
  let uv : A ⟶ Y := U.v
  let Z : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} uv j
  let π₁ : Z ⟶ A := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} uv j
  let π₂ : Z ⟶ V := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} uv j
  let E (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : CategoryTheory.Equivalence (Z.obj b) (A.obj b) :=
    letI : (π₁.app b).toFunctor.IsEquivalence := hπ1eq b.as.unop
    (π₁.app b).toFunctor.asEquivalence
  have thinZ : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : Z.obj b} (f g : x ⟶ y), f = g := by
    intro b x y f g
    exact (E b).functor.map_injective (thinOfPresheaf b _ _)
  let invπ₁ : A ⟶ Z :=
    { app := fun b => Cat.Hom.ofFunctor (E b).inverse
      naturality := fun {b₁ b₂} u =>
        Cat.Hom.isoMk <| NatIso.ofComponents
          (fun x => (E b₂).fullyFaithfulFunctor.preimageIso
            ((E b₂).counitIso.app ((A.map u).toFunctor.obj x) ≪≫
              (A.map u).toFunctor.mapIso ((E b₁).counitIso.app x).symm ≪≫
              ((Cat.Hom.toNatIso (π₁.naturality u)).app ((E b₁).inverse.obj x)).symm))
          (fun _ => thinZ b₂ _ _)
      naturality_naturality := fun θ => by
        ext x; exact thinZ _ _ _
      naturality_id := fun b => by
        ext x; exact thinZ b _ _
      naturality_comp := fun u v => by
        ext x; exact thinZ _ _ _ }
  let unit : 𝟙 A ≅ invπ₁ ≫ π₁ :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun x => ((E b).counitIso.app x).symm)
        (fun _ => thinOfPresheaf b _ _))
      (fun _ => by ext x; exact thinOfPresheaf _ _ _)
  let counit : π₁ ≫ invπ₁ ≅ 𝟙 Z :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun z => ((E b).unitIso.app z).symm)
        (fun _ => thinZ b _ _))
      (fun _ => by ext z; exact thinZ _ _ _)
  let eBicat : Bicategory.Equivalence A Z :=
    Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  let v' : A.StrongTrans V := eBicat.hom.vcomp π₂
  have hv'_etale : IsRepresentableWith (HoldsViaSome @Etale) v' :=
    IsRepresentableWith.comp_equivalence eBicat hπ2etale
  let hComm : π₁ ≫ uv ≅ π₂ ≫ j :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk <| NatIso.ofComponents (fun z => z.iso) (fun k => k.w))
      (fun {b₁ b₂} u => by
        ext z
        have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} uv j u.as z
        have hcomp1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app π₁ uv u z
        have hcomp2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app π₂ j u z
        have hj_inv := Cat.Hom.inv_hom_id_toNatTrans_app (j.naturality u) z.snd
        change (((Z.map u).toFunctor.obj z).iso.hom) ≫
            ((π₂ ≫ j).naturality u).hom.toNatTrans.app z =
          ((π₁ ≫ uv).naturality u).hom.toNatTrans.app z ≫
            (Y.map u).toFunctor.map z.iso.hom
        rw [hcomp1, hcomp2]
        erw [h1]
        change ((uv.naturality u).hom.toNatTrans.app z.fst ≫
            (Y.map u).toFunctor.map z.iso.hom ≫
            (j.naturality u).inv.toNatTrans.app z.snd) ≫
            (j.app b₂).toFunctor.map (𝟙 _) ≫
            (j.naturality u).hom.toNatTrans.app z.snd =
          ((uv.app b₂).toFunctor.map (𝟙 _) ≫
            (uv.naturality u).hom.toNatTrans.app z.fst) ≫
            (Y.map u).toFunctor.map z.iso.hom
        rw [(uv.app b₂).toFunctor.map_id, (j.app b₂).toFunctor.map_id, Category.id_comp]
        have hid : 𝟙 _ ≫ (j.naturality u).hom.toNatTrans.app z.snd =
            (j.naturality u).hom.toNatTrans.app z.snd := Category.id_comp _
        erw [hid]
        rw [Category.assoc, Category.assoc, hj_inv]
        exact congrArg (_ ≫ ·) (Category.comp_id _))
  let hIso : @Iso (A ⟶ Y) _ (Pseudofunctor.StrongTrans.vcomp v' j) uv :=
    (α_ eBicat.hom π₂ j) ≪≫
      Bicategory.whiskerLeftIso eBicat.hom hComm.symm ≪≫
      (α_ eBicat.hom π₁ uv).symm ≪≫
      Bicategory.whiskerRightIso eBicat.unit.symm uv ≪≫
      (λ_ uv)
  have hv'j_etale : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.StrongTrans.vcomp v' j) :=
    isRepresentableWith_of_iso hIso U.isEtale
  exact ⟨v', hIso, hv'_etale, hv'j_etale⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

private theorem isGroupoidValued_catPower
    {F : SchPseudofunctor.{u}} (hF : IsGroupoidValued F) (I : Type) :
    IsGroupoidValued (F.comp (catPower I)) := by
  intro T
  refine ⟨fun {x y} g => ?_⟩
  have : ∀ i, IsIso (g i) := fun i => (hF T).all_isIso _
  exact ⟨fun i => inv (g i), funext fun i => IsIso.hom_inv_id (g i),
    funext fun i => IsIso.inv_hom_id (g i)⟩

private theorem isGroupoidValued_relativeCechLevel
    {G H : SchPseudofunctor.{u}} (hG : IsGroupoidValued G) (hH : IsGroupoidValued H)
    (t : H ⟶ G) (I : Type) :
    IsGroupoidValued (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 G) t) := by
  intro T
  exact twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1}
    (C := Scheme.{u}) (𝟙 G ≫ relativeCechPowerDiagonal I G)
    (relativeCechPowerHom I t) (fun S => hG S)
    (fun S => isGroupoidValued_catPower hH I S) T

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a representable morphism of pseudofunctors in groupoids with a
fibrewise equivalence preserves representability with property `P`. -/
private theorem isRepresentableWith_precomp_isEquivalence
    {F G H : SchPseudofunctor.{u}} (hF : IsGroupoidValued F)
    (e : F ⟶ G) (he : ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence)
    {f : G ⟶ H} {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f) :
    IsRepresentableWith P (e ≫ f) := by
  refine ⟨hF, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, hPR⟩ := hf.2.2 T t
  let E : ∀ b : Scheme.{u}ᵒᵖ, (F.obj ⟨b⟩ : Type (u + 1)) ≌ (G.obj ⟨b⟩ : Type (u + 1)) :=
    fun b =>
      letI := he b
      (e.app ⟨b⟩).toFunctor.asEquivalence
  let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        { fst := (e.app ⟨b⟩).toFunctor.obj x.fst
          snd := x.snd
          iso := x.iso }
      map := fun φ =>
        { fst := (e.app ⟨b⟩).toFunctor.map φ.fst
          snd := φ.snd
          w := φ.w }
      map_id := fun x => by ext <;> simp
      map_comp := fun φ ψ => by ext <;> simp }
  let Φ : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun y =>
        { fst := (E b).inverse.obj y.fst
          snd := y.snd
          iso := (f.app ⟨b⟩).toFunctor.mapIso ((E b).counitIso.app y.fst) ≪≫ y.iso }
      map := fun {y₁ y₂} φ =>
        { fst := (E b).inverse.map φ.fst
          snd := φ.snd
          w := by
            change (f.app ⟨b⟩).toFunctor.map ((E b).functor.map ((E b).inverse.map φ.fst)) ≫
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y₂.fst) ≫ y₂.iso.hom) =
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y₁.fst) ≫ y₁.iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map φ.snd
            have hnat : (E b).functor.map ((E b).inverse.map φ.fst) ≫
                (E b).counitIso.hom.app y₂.fst =
                (E b).counitIso.hom.app y₁.fst ≫ φ.fst :=
              (E b).counitIso.hom.naturality φ.fst
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hnat,
              CategoryTheory.Functor.map_comp, Category.assoc, φ.w, Category.assoc] }
      map_id := fun y => by ext <;> simp
      map_comp := fun φ ψ => by ext <;> simp }
  let eqv : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    CategoryTheory.Equivalence.mk (Φ b) (Ψ b)
      (NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso ((E b).counitIso.app y.fst).symm (Iso.refl y.snd)
          (by
            change (f.app ⟨b⟩).toFunctor.map ((E b).counitIso.inv.app y.fst) ≫
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y.fst) ≫ y.iso.hom) =
              y.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
            simp))
        (fun φ => by
          ext
          · exact (E b).counitIso.inv.naturality φ.fst
          · simp [Φ, Ψ]))
      (NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso ((E b).unitIso.app x.fst).symm (Iso.refl x.snd)
          (by
            have htri : (E b).functor.map ((E b).unitIso.inv.app x.fst) =
                (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
              calc (E b).functor.map ((E b).unitIso.inv.app x.fst)
                  = (E b).functor.map ((E b).unitIso.inv.app x.fst) ≫ 𝟙 _ :=
                    (Category.comp_id _).symm
                _ = (E b).functor.map ((E b).unitIso.inv.app x.fst) ≫
                      ((E b).functor.map ((E b).unitIso.hom.app x.fst) ≫
                        (E b).counitIso.hom.app ((E b).functor.obj x.fst)) := by
                    dsimp
                    rw [(E b).functor_unitIso_comp]
                _ = (E b).functor.map ((E b).unitIso.inv.app x.fst ≫
                      (E b).unitIso.hom.app x.fst) ≫
                      (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
                    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                _ = (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
                    rw [Iso.inv_hom_id_app]
                    simp
            change (f.app ⟨b⟩).toFunctor.map ((E b).functor.map ((E b).unitIso.inv.app x.fst)) ≫
                x.iso.hom =
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app ((E b).functor.obj x.fst)) ≫
                x.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 x.snd)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            exact congrArg (fun k => (f.app ⟨b⟩).toFunctor.map k ≫ x.iso.hom) htri))
        (fun φ => by
          ext
          · exact (E b).unitIso.inv.naturality φ.fst
          · simp [Φ, Ψ]))
  have hmap_iso : ∀ {F' : SchPseudofunctor.{u}} (g : F'.StrongTrans H)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F') (H := H)
        (G := (schemeStack T).toSchPseudofunctor) g t u).obj x).iso.hom =
        (g.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (H.map u.toLoc).toFunctor.map x.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd := fun _ _ _ _ _ => rfl
  let θ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := H)
        (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u ⋙ Ψ b' ≅
        Ψ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := G) (H := H)
          (G := (schemeStack T).toSchPseudofunctor) f t u := fun {b b'} u =>
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (e.naturality u.toLoc)).app x.fst)
        (Iso.refl _)
        (by
          have hvcomp :
              (f.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj x.fst) =
                ((e ≫ f).naturality u.toLoc).hom.toNatTrans.app x.fst := by
            change _ =
              ((Pseudofunctor.StrongTrans.vcomp e f).naturality u.toLoc).hom.toNatTrans.app x.fst
            simp only [Pseudofunctor.StrongTrans.vcomp,
              Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
              Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
              Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
            simp
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            hmap_iso f u ((Ψ b).obj x), hmap_iso (e ≫ f) u x, ← hvcomp, Category.assoc]
          rfl))
      (fun φ => by
        ext
        · exact (Cat.Hom.toNatIso (e.naturality u.toLoc)).hom.naturality φ.fst
        · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd ≫ 𝟙 _ =
            𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd
          rw [Category.comp_id, Category.id_comp])
  let nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := G) (H := H)
        (G := (schemeStack T).toSchPseudofunctor) f t u ⋙ Φ b' ≅
        Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := H)
          (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u := fun {b b'} u =>
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (eqv b).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Φ b)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (θ u).symm (Φ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := H)
              (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u)
            (eqv b').counitIso ≪≫
          Functor.rightUnitor _)
  let R' : SpaceRep (e ≫ f) t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ Φ b
      isEquivalence := fun b => by
        have : (R.equiv b).IsEquivalence := R.isEquivalence b
        have : (Φ b).IsEquivalence := (eqv b).isEquivalence_functor
        infer_instance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (nat u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    rfl
  exact ⟨R', htoBase ▸ hPR⟩

set_option backward.isDefEq.respectTransparency false in
/-- For an injective reindexing `r : J → I` with finite `I` and a representable smooth
morphism `t : H ⟶ G`, the target reindexing map `relativeCechReindex r (𝟙 G) t` is
representable smooth (it is a base change of `relativeCechPowerHom` on `I \ range r`). -/
@[blueprint "relative_cech_reindex_smooth"]
theorem relativeCechReindex_representableSmooth
    {G H : SchPseudofunctor.{u}} (hG : IsGroupoidValued G) (hH : IsGroupoidValued H)
    (t : H ⟶ G)
    (ht : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) t)
    {I J : Type} [Finite I] (r : J → I) (hr : Function.Injective r) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) := by
  classical
  let K : Type := {i : I // i ∉ Set.range r}
  have : Finite K := Subtype.finite
  let powK : H.comp (catPower K) ⟶ G.comp (catPower K) := relativeCechPowerHom K t
  have hpowK : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) powK :=
    relativeCechPowerHom_smooth t ht (I := K)
  let lvlI := relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 G) t
  let lvlJ := relativeCechLevel.{u + 1, u, u, u + 1} J (𝟙 G) t
  have hLvlI : IsGroupoidValued lvlI := isGroupoidValued_relativeCechLevel hG hH t I
  have hLvlJ : IsGroupoidValued lvlJ := isGroupoidValued_relativeCechLevel hG hH t J
  let baseK : lvlJ ⟶ G.comp (catPower K) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (𝟙 G ≫ relativeCechPowerDiagonal J G) (relativeCechPowerHom J t) ≫
      relativeCechPowerDiagonal K G
  let projK (H' : SchPseudofunctor.{u}) : H'.comp (catPower I) ⟶ H'.comp (catPower K) :=
    { app := fun a =>
        ({ obj := fun x k => x k.1
           map := fun m k => m k.1 } : (I → H'.obj a) ⥤ (K → H'.obj a)).toCatHom
      naturality := fun _ => Iso.refl _
      naturality_naturality := by
        intro a b k l eq_kl
        obtain rfl : k = l := LocallyDiscrete.eq_of_hom eq_kl
        obtain rfl : eq_kl = 𝟙 k := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext x; funext i
        change 𝟙 ((H'.map k).toFunctor.obj (x i.1)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        rfl
      naturality_id := by
        intro a; ext x; funext i
        change 𝟙 _ ≫ ((H'.mapId a).hom.toNatTrans.app (x i.1) ≫ 𝟙 _) =
          ((H'.mapId a).hom.toNatTrans.app (x i.1) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
        simp
      naturality_comp := by
        intro a b c k l; ext x; funext i
        change 𝟙 _ ≫ ((H'.mapComp k l).hom.toNatTrans.app (x i.1) ≫ 𝟙 _) =
          ((H'.mapComp k l).hom.toNatTrans.app (x i.1) ≫ 𝟙 _) ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (H'.map l).toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp }
  let restrictK : lvlI ⟶ H.comp (catPower K) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (𝟙 G ≫ relativeCechPowerDiagonal I G) (relativeCechPowerHom I t) ≫
      projK H
  let cellApp (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ baseK).app a) ≅
      ((restrictK ≫ powK).app a) :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        { hom := fun k : K => x.iso.hom k.1
          inv := fun k : K => x.iso.inv k.1
          hom_inv_id := funext fun k => congrFun x.iso.hom_inv_id k.1
          inv_hom_id := funext fun k => congrFun x.iso.inv_hom_id k.1 })
      (fun m => funext fun k => congrFun m.w k.1))
  let cell : relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ baseK ≅ restrictK ≫ powK :=
    Pseudofunctor.StrongTrans.isoMk cellApp
      (by
        intro a b k; ext x; funext k'
        have hI := congrFun (twoFibreProduct_map_obj_iso_hom.{u, u + 1}
          (𝟙 G ≫ relativeCechPowerDiagonal I G) (relativeCechPowerHom I t) k.as x) k'.1
        have hcancel : (t.naturality k).inv.toNatTrans.app (x.snd k'.1) ≫
            (t.naturality k).hom.toNatTrans.app (x.snd k'.1) = 𝟙 _ :=
          congrArg (fun η => η.toNatTrans.app (x.snd k'.1)) (t.naturality k).inv_hom_id
        have hI' : (((lvlI.map k).toFunctor.obj x).iso.hom k'.1) =
            (G.map k).toFunctor.map (x.iso.hom k'.1) ≫
              (t.naturality k).inv.toNatTrans.app (x.snd k'.1) := by
          change _ = (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ _ ≫ _ at hI
          simp only [Category.id_comp] at hI
          exact hI
        have hvcomp : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}} (η : F₁ ⟶ F₂) (θ : F₂ ⟶ F₃)
            {a' b' : LocallyDiscrete Scheme.{u}ᵒᵖ} (k' : a' ⟶ b') (x' : F₁.obj a'),
            ((η ≫ θ).naturality k').hom.toNatTrans.app x' =
              (θ.app b').toFunctor.map ((η.naturality k').hom.toNatTrans.app x') ≫
                (θ.naturality k').hom.toNatTrans.app ((η.app a').toFunctor.obj x') := by
          intro F₁ F₂ F₃ η θ a' b' k' x'
          change ((Oplax.StrongTrans.vcomp η.toOplax θ.toOplax).naturality k').hom.toNatTrans.app x' = _
          rw [Oplax.StrongTrans.vcomp_naturality_hom]
          simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app]
          simp
          exact Category.id_comp _
        have h1 : (((relativeCechLevel I (𝟙 G) t).map k ◁ (cellApp b).hom ≫
            ((restrictK ≫ powK).naturality k).hom).toNatTrans.app x) k' =
            (((lvlI.map k).toFunctor.obj x).iso.hom k'.1) ≫
              (t.naturality k).hom.toNatTrans.app (x.snd k'.1) := by
          have hcomp : (((restrictK ≫ powK).naturality k).hom.toNatTrans.app x) k' =
              (t.naturality k).hom.toNatTrans.app (x.snd k'.1) := by
            rw [hvcomp restrictK powK k x, hvcomp _ (projK H) k x]
            simp [powK, projK, relativeCechPowerHom,
              TauCeti.Stack.twoFiberProduct.snd]
            change (t.app b).toFunctor.map (𝟙 _) ≫ _ = _
            rw [(t.app b).toFunctor.map_id, Category.id_comp]
            rfl
          rw [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Pi.comp_apply, hcomp]
          rfl
        have h2 : (((relativeCechReindex r (𝟙 G) t ≫ baseK).naturality k).hom ≫
            (cellApp a).hom ▷ (Pseudofunctor.comp G (catPower K)).map k).toNatTrans.app x k' =
            (G.map k).toFunctor.map (x.iso.hom k'.1) := by
          have hcomp : (((relativeCechReindex r (𝟙 G) t ≫ baseK).naturality k).hom.toNatTrans.app x) k' =
              𝟙 _ := by
            rw [hvcomp (relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) baseK k x,
              hvcomp _ (relativeCechPowerDiagonal K G) k _]
            simp [baseK, relativeCechPowerDiagonal, relativeCechReindex,
              TauCeti.Stack.twoFiberProduct.fst]
            change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
            exact Category.id_comp _
          rw [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Pi.comp_apply, hcomp, Category.id_comp]
          rfl
        rw [h1, h2, hI', Category.assoc, hcancel]
        exact Category.comp_id _)
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} baseK powK
  have hfst : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) fst :=
    twoFiberProductFst_isRepresentableWith_gen baseK powK hLvlJ hpowK.1 hpowK
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} baseK powK
    (relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) restrictK cell
  let eJK : J ⊕ K ≃ I := Equiv.ofBijective (Sum.elim r Subtype.val)
    ⟨by
        rintro (j₁ | k₁) (j₂ | k₂) h
        · exact congrArg Sum.inl (hr h)
        · exact (k₂.2 ⟨j₁, h⟩).elim
        · exact (k₁.2 ⟨j₂, h.symm⟩).elim
        · exact congrArg Sum.inr (Subtype.ext h),
      by
        intro i
        by_cases h : i ∈ Set.range r
        · exact ⟨Sum.inl h.choose, h.choose_spec⟩
        · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩⟩
  have heJK_inl (j : J) : eJK.symm (r j) = Sum.inl j := eJK.symm_apply_apply (Sum.inl j)
  have heJK_inr (k : K) : eJK.symm k.1 = Sum.inr k := eJK.symm_apply_apply (Sum.inr k)
  have hL : ∀ b : Scheme.{u}ᵒᵖ, (L.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    let Lb := (L.app ⟨b⟩).toFunctor
    let mkSnd (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (s : J ⊕ K) : H.obj ⟨b⟩ :=
      match s with
      | Sum.inl j => p.fst.snd j
      | Sum.inr k => p.snd k
    let mkHom (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (s : J ⊕ K) : p.fst.fst ⟶ (t.app ⟨b⟩).toFunctor.obj (mkSnd p s) :=
      match s with
      | Sum.inl j => p.fst.iso.hom j
      | Sum.inr k => p.iso.hom k
    let mkInv (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (s : J ⊕ K) : (t.app ⟨b⟩).toFunctor.obj (mkSnd p s) ⟶ p.fst.fst :=
      match s with
      | Sum.inl j => p.fst.iso.inv j
      | Sum.inr k => p.iso.inv k
    let R : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor ⥤
        lvlI.obj ⟨b⟩ :=
      { obj := fun p =>
          { fst := p.fst.fst
            snd := fun i => mkSnd p (eJK.symm i)
            iso :=
              { hom := fun i => mkHom p (eJK.symm i)
                inv := fun i => mkInv p (eJK.symm i)
                hom_inv_id := funext fun i => by
                  change mkHom p (eJK.symm i) ≫ mkInv p (eJK.symm i) = 𝟙 _
                  generalize eJK.symm i = s
                  cases s with
                  | inl j => exact congrFun p.fst.iso.hom_inv_id j
                  | inr k => exact congrFun p.iso.hom_inv_id k
                inv_hom_id := funext fun i => by
                  change mkInv p (eJK.symm i) ≫ mkHom p (eJK.symm i) = 𝟙 _
                  generalize eJK.symm i = s
                  cases s with
                  | inl j => exact congrFun p.fst.iso.inv_hom_id j
                  | inr k => exact congrFun p.iso.inv_hom_id k } }
        map := fun {p₁ p₂} m =>
          let mkMor (s : J ⊕ K) : mkSnd p₁ s ⟶ mkSnd p₂ s :=
            match s with
            | Sum.inl j => m.fst.snd j
            | Sum.inr k => m.snd k
          { fst := m.fst.fst
            snd := fun i => mkMor (eJK.symm i)
            w := funext fun i => by
              change m.fst.fst ≫ mkHom p₂ (eJK.symm i) =
                mkHom p₁ (eJK.symm i) ≫ (t.app ⟨b⟩).toFunctor.map (mkMor (eJK.symm i))
              generalize eJK.symm i = s
              cases s with
              | inl j => exact congrFun m.fst.w j
              | inr k => exact congrFun m.w k }
        map_id := fun p => by
          apply CategoricalPullback.hom_ext
          · rfl
          · funext i
            change (match eJK.symm i with | Sum.inl j => 𝟙 (p.fst.snd j) | Sum.inr k => 𝟙 (p.snd k)) =
              𝟙 (mkSnd p (eJK.symm i))
            generalize eJK.symm i = s
            cases s <;> rfl
        map_comp := fun {p₁ p₂ p₃} m₁ m₂ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · funext i
            let mkM (a b : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
                (m : a ⟶ b) (s : J ⊕ K) : mkSnd a s ⟶ mkSnd b s :=
              match s with
              | Sum.inl j => m.fst.snd j
              | Sum.inr k => m.snd k
            change mkM p₁ p₃ (m₁ ≫ m₂) (eJK.symm i) =
              mkM p₁ p₂ m₁ (eJK.symm i) ≫ mkM p₂ p₃ m₂ (eJK.symm i)
            generalize eJK.symm i = s
            cases s <;> rfl }
    have h_uI_obj (x : lvlI.obj ⟨b⟩) (i : I) : x.snd i = mkSnd (Lb.obj x) (eJK.symm i) := by
      have hs : eJK (eJK.symm i) = i := eJK.apply_symm_apply i
      have : ∀ s : J ⊕ K, x.snd (eJK s) = mkSnd (Lb.obj x) s := fun s => by cases s <;> rfl
      exact (congrArg x.snd hs.symm).trans (this (eJK.symm i))
    have h_uI_hom_w (x : lvlI.obj ⟨b⟩) (i : I) :
        𝟙 x.fst ≫ mkHom (Lb.obj x) (eJK.symm i) =
          x.iso.hom i ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom (h_uI_obj x i)) := by
      have hw : ∀ (i' : I) (s : J ⊕ K) (h : eJK.symm i' = s) (he : x.snd i' = mkSnd (Lb.obj x) s),
          𝟙 x.fst ≫ mkHom (Lb.obj x) s =
            x.iso.hom i' ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
        intro i' s h he
        have hi : i' = eJK s := by simpa [h] using (eJK.apply_symm_apply i').symm
        subst hi; cases s <;>
          (simp only [mkHom, Lb, eJK, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr,
            eqToHom_refl, Category.id_comp]; rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm)
      exact hw i (eJK.symm i) rfl (h_uI_obj x i)
    have h_uI_inv_w (x : lvlI.obj ⟨b⟩) (i : I) :
        𝟙 x.fst ≫ x.iso.hom i =
          mkHom (Lb.obj x) (eJK.symm i) ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom (h_uI_obj x i).symm) := by
      have hw : ∀ (i' : I) (s : J ⊕ K) (h : eJK.symm i' = s) (he : mkSnd (Lb.obj x) s = x.snd i'),
          𝟙 x.fst ≫ x.iso.hom i' =
            mkHom (Lb.obj x) s ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
        intro i' s h he
        have hi : i' = eJK s := by simpa [h] using (eJK.apply_symm_apply i').symm
        subst hi; cases s <;>
          (simp only [mkHom, Lb, eJK, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr,
            eqToHom_refl, Category.id_comp]; rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm)
      exact hw i (eJK.symm i) rfl (h_uI_obj x i).symm
    let uI : 𝟭 (lvlI.obj ⟨b⟩) ≅ Lb ⋙ R :=
      NatIso.ofComponents (fun x =>
        { hom :=
            { fst := 𝟙 x.fst
              snd := fun i => eqToHom (h_uI_obj x i)
              w := funext (h_uI_hom_w x) }
          inv :=
            { fst := 𝟙 x.fst
              snd := fun i => eqToHom (h_uI_obj x i).symm
              w := funext (h_uI_inv_w x) }
          hom_inv_id := by
            apply CategoricalPullback.hom_ext
            · exact Category.id_comp _
            · funext i; exact eqToHom_trans (h_uI_obj x i) (h_uI_obj x i).symm
          inv_hom_id := by
            apply CategoricalPullback.hom_ext
            · exact Category.id_comp _
            · funext i; exact eqToHom_trans (h_uI_obj x i).symm (h_uI_obj x i) })
        (fun {x y} m => by
          apply CategoricalPullback.hom_ext
          · change m.fst ≫ 𝟙 _ = 𝟙 _ ≫ m.fst
            rw [Category.comp_id, Category.id_comp]
          · funext i
            let mkM (s : J ⊕ K) : mkSnd (Lb.obj x) s ⟶ mkSnd (Lb.obj y) s :=
              match s with
              | Sum.inl j => m.snd (r j)
              | Sum.inr k => m.snd k.1
            have hnat : ∀ (i' : I) (s : J ⊕ K) (h : eJK.symm i' = s)
                (hx : x.snd i' = mkSnd (Lb.obj x) s) (hy : y.snd i' = mkSnd (Lb.obj y) s),
                m.snd i' ≫ eqToHom hy = eqToHom hx ≫ mkM s := by
              intro i' s h hx hy
              have hi : i' = eJK s := by simpa [h] using (eJK.apply_symm_apply i').symm
              subst hi; cases s <;>
                (simp only [eqToHom_refl]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
            exact hnat i (eJK.symm i) rfl (h_uI_obj x i) (h_uI_obj y i))
    have h_inl_w (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (j : J) (s : J ⊕ K) (hs : s = Sum.inl j) (he : mkSnd p s = p.fst.snd j) :
        𝟙 p.fst.fst ≫ p.fst.iso.hom j =
          mkHom p s ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
      subst hs; simp only [mkHom, eqToHom_refl, Category.id_comp]
      rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm
    have h_inr_w (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (k : K) (s : J ⊕ K) (hs : s = Sum.inr k) (he : mkSnd p s = p.snd k) :
        𝟙 p.fst.fst ≫ p.iso.hom k =
          mkHom p s ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
      subst hs; simp only [mkHom, eqToHom_refl, Category.id_comp]
      rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm
    have h_inl_w_inv (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (j : J) (s : J ⊕ K) (hs : s = Sum.inl j) (he : p.fst.snd j = mkSnd p s) :
        𝟙 p.fst.fst ≫ mkHom p s =
          p.fst.iso.hom j ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
      subst hs; simp only [mkHom, eqToHom_refl, Category.id_comp]
      rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm
    have h_inr_w_inv (p : CategoricalPullback (baseK.app ⟨b⟩).toFunctor (powK.app ⟨b⟩).toFunctor)
        (k : K) (s : J ⊕ K) (hs : s = Sum.inr k) (he : p.snd k = mkSnd p s) :
        𝟙 p.fst.fst ≫ mkHom p s =
          p.iso.hom k ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom he) := by
      subst hs; simp only [mkHom, eqToHom_refl, Category.id_comp]
      rw [(t.app ⟨b⟩).toFunctor.map_id]; exact (Category.comp_id _).symm
    let cI : R ⋙ Lb ≅ 𝟭 _ :=
      NatIso.ofComponents (fun p =>
        { hom :=
            { fst :=
                { fst := 𝟙 p.fst.fst
                  snd := fun j => eqToHom (by
                    change mkSnd p (eJK.symm (r j)) = p.fst.snd j
                    rw [heJK_inl j])
                  w := funext fun j => h_inl_w p j (eJK.symm (r j)) (heJK_inl j) _ }
              snd := fun k => eqToHom (by
                change mkSnd p (eJK.symm k.1) = p.snd k
                rw [heJK_inr k])
              w := funext fun k => h_inr_w p k (eJK.symm k.1) (heJK_inr k) _ }
          inv :=
            { fst :=
                { fst := 𝟙 p.fst.fst
                  snd := fun j => eqToHom (by
                    change p.fst.snd j = mkSnd p (eJK.symm (r j))
                    rw [heJK_inl j])
                  w := funext fun j => h_inl_w_inv p j (eJK.symm (r j)) (heJK_inl j) _ }
              snd := fun k => eqToHom (by
                change p.snd k = mkSnd p (eJK.symm k.1)
                rw [heJK_inr k])
              w := funext fun k => h_inr_w_inv p k (eJK.symm k.1) (heJK_inr k) _ }
          hom_inv_id := by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · exact Category.id_comp _
              · funext j
                have h : mkSnd p (eJK.symm (r j)) = p.fst.snd j := by rw [heJK_inl j]
                exact (eqToHom_trans h h.symm).trans (eqToHom_refl _ _)
            · funext k
              have h : mkSnd p (eJK.symm k.1) = p.snd k := by rw [heJK_inr k]
              exact (eqToHom_trans h h.symm).trans (eqToHom_refl _ _)
          inv_hom_id := by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · exact Category.id_comp _
              · funext j
                have h : mkSnd p (eJK.symm (r j)) = p.fst.snd j := by rw [heJK_inl j]
                exact (eqToHom_trans h.symm h).trans (eqToHom_refl _ _)
            · funext k
              have h : mkSnd p (eJK.symm k.1) = p.snd k := by rw [heJK_inr k]
              exact (eqToHom_trans h.symm h).trans (eqToHom_refl _ _) })
        (fun {p₁ p₂} m => by
          let mkMor (s : J ⊕ K) : mkSnd p₁ s ⟶ mkSnd p₂ s :=
            match s with
            | Sum.inl j' => m.fst.snd j'
            | Sum.inr k' => m.snd k'
          have h_nat_inl (j : J) (s : J ⊕ K) (hs : s = Sum.inl j) :
              mkMor s ≫ eqToHom (by change mkSnd p₂ s = p₂.fst.snd j; rw [hs]) =
              eqToHom (by change mkSnd p₁ s = p₁.fst.snd j; rw [hs]) ≫ m.fst.snd j := by
            subst hs; simp [mkMor]
          have h_nat_inr (k : K) (s : J ⊕ K) (hs : s = Sum.inr k) :
              mkMor s ≫ eqToHom (by change mkSnd p₂ s = p₂.snd k; rw [hs]) =
              eqToHom (by change mkSnd p₁ s = p₁.snd k; rw [hs]) ≫ m.snd k := by
            subst hs; simp [mkMor]
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · change m.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ m.fst.fst
              rw [Category.comp_id, Category.id_comp]
            · funext j; exact h_nat_inl j (eJK.symm (r j)) (heJK_inl j)
          · funext k; exact h_nat_inr k (eJK.symm k.1) (heJK_inr k))
    exact (CategoryTheory.Equivalence.mk Lb R uI cI).isEquivalence_functor
  have hcomp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) (L ≫ fst) :=
    isRepresentableWith_precomp_isEquivalence hLvlI L hL hfst
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} baseK powK
      (relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) restrictK cell)
    hcomp

end HodgeAtoms.Stack

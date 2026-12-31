module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.co_grothendieck_comp_ulift
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.co_grothendieck_comp_ulift.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.slice_map_e_vertical.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Maps out of a slice extension

A strong transformation `j` from a pseudofunctor `Q` on `C/S` to the restriction of a pseudofunctor
`W` on `C` induces a functor from the total category of `Q` to that of `W`. When that functor is an
equivalence, maps from `W` into a pseudofunctor in groupoids are the same as maps from `Q` into its
restriction. Slice inclusions, and their lifts to a larger universe of morphisms, are examples. -/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (comp_ι_map_eq ι_map_comp_eq)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w w'

set_option backward.isDefEq.respectTransparency false in
/-- The functor from the total category of a pseudofunctor restricted to schemes over `S`
to the total category of the original pseudofunctor, forgetting the structure morphism
to `S`. -/
private def compGrothForget {C : Type u} [Category.{v} C] {S : C}
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}) :
    ((Over.forget S).op.toPseudofunctor.comp H).CoGrothendieck ⥤ H.CoGrothendieck where
  obj X := ⟨X.base.left, X.fiber⟩
  map φ := Pseudofunctor.CoGrothendieck.Hom.mk φ.base.left φ.fiber
  map_id X := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
    show (((Over.forget S).op.toPseudofunctor.comp H).mapId ⟨op X.base⟩).inv.toNatTrans.app
        X.fiber = _
    rw [Pseudofunctor.comp_mapId, Functor.toPseudofunctor_mapId, Iso.trans_inv]
    simp [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_eqToHom, Functor.toPseudofunctor_obj,
      Category.comp_id]
    rfl
  map_comp φ ψ := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
    show φ.fiber ≫ (((Over.forget S).op.toPseudofunctor.comp H).map
        φ.base.op.toLoc).toFunctor.map ψ.fiber ≫
      (((Over.forget S).op.toPseudofunctor.comp H).mapComp ψ.base.op.toLoc
        φ.base.op.toLoc).inv.toNatTrans.app _ = _
    rw [Pseudofunctor.comp_mapComp, Functor.toPseudofunctor_mapComp, Iso.trans_inv]
    simp [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_eqToHom, Functor.toPseudofunctor_map,
      Functor.toPseudofunctor_obj, Category.comp_id]
    rfl


private lemma compGrothForget_map_injective {C : Type u} [Category.{v} C] {S : C}
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'})
    {a b : ((Over.forget S).op.toPseudofunctor.comp H).CoGrothendieck} (f g : a ⟶ b)
    (h : (compGrothForget H).map f = (compGrothForget H).map g) : f = g := by
  obtain ⟨fb, ff⟩ := f
  obtain ⟨gb, gf⟩ := g
  obtain rfl : fb = gb :=
    Over.OverMorphism.ext (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)
  have h2 := Pseudofunctor.CoGrothendieck.Hom.congr h
  obtain rfl : ff = gf := h2.trans (Category.comp_id _)
  rfl

/-- Two maps into a restricted pseudofunctor are isomorphic when their total functors, pushed
down to the total category of the unrestricted one, are isomorphic over the identity. -/
private theorem strongTransIso_of_compGrothForget {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α β : F ⟶ (Over.forget S).op.toPseudofunctor.comp H)
    (e : Pseudofunctor.CoGrothendieck.map α ⋙ compGrothForget H ≅
      Pseudofunctor.CoGrothendieck.map β ⋙ compGrothForget H)
    (he : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.hom.app x) = 𝟙 x.base.left) :
    Nonempty (α ≅ β) := by
  have hi : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.inv.app x) = 𝟙 x.base.left := by
    intro x
    have h := congrArg (Pseudofunctor.CoGrothendieck.forget H).map (e.hom_inv_id_app x)
    rw [Functor.map_comp, he x] at h
    exact (Category.id_comp _).symm.trans (h.trans (CategoryTheory.Functor.map_id _ _))
  let up : ∀ x : F.CoGrothendieck, (Pseudofunctor.CoGrothendieck.map α).obj x ⟶
      (Pseudofunctor.CoGrothendieck.map β).obj x := fun x =>
    ⟨Over.homMk (e.hom.app x).base
      ((congrArg (· ≫ x.base.hom) (he x)).trans (Category.id_comp _)), (e.hom.app x).fiber⟩
  let dn : ∀ x : F.CoGrothendieck, (Pseudofunctor.CoGrothendieck.map β).obj x ⟶
      (Pseudofunctor.CoGrothendieck.map α).obj x := fun x =>
    ⟨Over.homMk (e.inv.app x).base
      ((congrArg (· ≫ x.base.hom) (hi x)).trans (Category.id_comp _)), (e.inv.app x).fiber⟩
  have hup : ∀ x, (compGrothForget H).map (up x) = e.hom.app x := fun x => rfl
  have hdn : ∀ x, (compGrothForget H).map (dn x) = e.inv.app x := fun x => rfl
  have hnat : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y),
      (Pseudofunctor.CoGrothendieck.map α).map f ≫ up y =
        up x ≫ (Pseudofunctor.CoGrothendieck.map β).map f := by
    intro x y f
    apply compGrothForget_map_injective H
    have h1 := (compGrothForget H).map_comp ((Pseudofunctor.CoGrothendieck.map α).map f) (up y)
    have h2 := (compGrothForget H).map_comp (up x) ((Pseudofunctor.CoGrothendieck.map β).map f)
    have h3 := e.hom.naturality f
    exact h1.trans (h3.trans h2.symm)
  let η : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
    NatIso.ofComponents
      (fun x => ⟨up x, dn x,
        compGrothForget_map_injective H _ _ (by
          rw [Functor.map_comp, hup, hdn, CategoryTheory.Functor.map_id]; exact e.hom_inv_id_app x),
        compGrothForget_map_injective H _ _ (by
          rw [Functor.map_comp, hup, hdn, CategoryTheory.Functor.map_id]; exact e.inv_hom_id_app x)⟩)
      (fun f => hnat f)
  exact strongTransIso_of_mapIso α β η (fun x => Over.OverMorphism.ext (he x))

/-- Pushing down commutes with whiskering a map of unrestricted pseudofunctors. -/
private def compGrothForgetWhisker {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (i : F ⟶ (Over.forget S).op.toPseudofunctor.comp G) (L : G ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L) ⋙
        compGrothForget H ≅
      (Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget G) ⋙
        Pseudofunctor.CoGrothendieck.map L :=
  NatIso.ofComponents (fun x => Iso.refl _) (by
    intro x y φ
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change ((i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L).app _).toFunctor.map φ.fiber ≫
        ((i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L).naturality
          φ.base.op.toLoc).hom.toNatTrans.app y.fiber =
      ((L.app ⟨op x.base.left⟩).toFunctor.map ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
          (i.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
        (L.naturality φ.base.left.op.toLoc).hom.toNatTrans.app _) ≫ 𝟙 _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    exact ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_comp
        (L.app ⟨op x.base.left⟩).toFunctor _ _)).trans (Category.assoc _ _ _))).symm)

/-- A map `j` from `Q` to the restriction of `W` whose total functor is an equivalence extends every
map from `Q` to the restriction of a pseudofunctor in groupoids. -/
private theorem exists_extension_of_total_isEquivalence {C : Type u} [Category.{v} C] {S : C}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {W V : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (hV : ∀ U : Cᵒᵖ, IsGroupoid (V.obj ⟨U⟩))
    (j : Q ⟶ (Over.forget S).op.toPseudofunctor.comp W)
    (hj : (Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget W).IsEquivalence)
    (t : Q ⟶ (Over.forget S).op.toPseudofunctor.comp V) :
    ∃ L : W ⟶ V, Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L ≅ t) := by
  let K := Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget W
  let G := Pseudofunctor.CoGrothendieck.map t ⋙ compGrothForget V
  haveI : K.IsEquivalence := hj
  let E := K.asEquivalence
  let over : (E.inverse ⋙ G) ⋙ Pseudofunctor.CoGrothendieck.forget V ≅
      Pseudofunctor.CoGrothendieck.forget W :=
    Functor.isoWhiskerRight E.counitIso (Pseudofunctor.CoGrothendieck.forget W)
  obtain ⟨L, e, he⟩ := HodgeAtoms.strongTrans_of_fibredFunctor hV (E.inverse ⋙ G) over
  refine ⟨L, ?_⟩
  let E1 := compGrothForgetWhisker j L
  let E2 : K ⋙ Pseudofunctor.CoGrothendieck.map L ≅ K ⋙ E.inverse ⋙ G :=
    Functor.isoWhiskerLeft K e
  let E3 : K ⋙ E.inverse ⋙ G ≅ G := Functor.isoWhiskerRight E.unitIso.symm G
  refine strongTransIso_of_compGrothForget _ _ (E1 ≪≫ E2 ≪≫ E3) (fun x => ?_)
  have h1 : (Pseudofunctor.CoGrothendieck.forget V).map (E1.hom.app x) = 𝟙 x.base.left := rfl
  have h3 : (Pseudofunctor.CoGrothendieck.forget V).map (E3.hom.app x) =
      over.hom.app (K.obj x) :=
    congrArg (Pseudofunctor.CoGrothendieck.forget W).map (E.counit_app_functor x).symm
  change (Pseudofunctor.CoGrothendieck.forget V).map
    (E1.hom.app x ≫ E2.hom.app x ≫ E3.hom.app x) = _
  rw [Functor.map_comp, Functor.map_comp, h1, h3]
  exact (Category.id_comp _).trans (he (K.obj x))

/-- Two maps out of `W` are isomorphic when their total functors become isomorphic over the base
after an equivalence onto the total category of `W`. -/
private theorem strongTransIso_of_precomp_isEquivalence {C : Type u} [Category.{v} C]
    {D : Type*} [Category* D] {W Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}} (K : D ⥤ W.CoGrothendieck)
    [K.IsEquivalence] (g₁ g₂ : W ⟶ Z)
    (θ : K ⋙ Pseudofunctor.CoGrothendieck.map g₁ ≅ K ⋙ Pseudofunctor.CoGrothendieck.map g₂)
    (hθ : ∀ d, (Pseudofunctor.CoGrothendieck.forget Z).map (θ.hom.app d) = 𝟙 (K.obj d).base) :
    Nonempty (g₁ ≅ g₂) := by
  let G₁ := Pseudofunctor.CoGrothendieck.map g₁
  let G₂ := Pseudofunctor.CoGrothendieck.map g₂
  let ε : ∀ x, K.obj (K.objPreimage x) ≅ x := K.objObjPreimageIso
  let η : G₁ ≅ G₂ := NatIso.ofComponents
    (fun x => (G₁.mapIso (ε x)).symm ≪≫ θ.app (K.objPreimage x) ≪≫ G₂.mapIso (ε x)) (by
      intro x y f
      obtain ⟨f', hf'⟩ := K.map_surjective ((ε x).hom ≫ f ≫ (ε y).inv)
      have h : G₁.map (K.map f') ≫ θ.hom.app _ = θ.hom.app _ ≫ G₂.map (K.map f') :=
        θ.hom.naturality f'
      have e₁ : G₁.map (K.map f') = G₁.map (ε x).hom ≫ G₁.map f ≫ G₁.map (ε y).inv := by
        rw [hf', Functor.map_comp, Functor.map_comp]
      have e₂ : G₂.map (K.map f') ≫ G₂.map (ε y).hom = G₂.map (ε x).hom ≫ G₂.map f := by
        rw [← Functor.map_comp, ← Functor.map_comp, hf', Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      change G₁.map f ≫ G₁.map (ε y).inv ≫ θ.hom.app _ ≫ G₂.map (ε y).hom =
        (G₁.map (ε x).inv ≫ θ.hom.app _ ≫ G₂.map (ε x).hom) ≫ G₂.map f
      have e₃ : G₁.map (ε x).inv ≫ G₁.map (ε x).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      calc G₁.map f ≫ G₁.map (ε y).inv ≫ θ.hom.app _ ≫ G₂.map (ε y).hom
          = (G₁.map (ε x).inv ≫ G₁.map (ε x).hom) ≫
              G₁.map f ≫ G₁.map (ε y).inv ≫ θ.hom.app _ ≫ G₂.map (ε y).hom := by
            rw [e₃, Category.id_comp]
        _ = G₁.map (ε x).inv ≫ (G₁.map (K.map f') ≫ θ.hom.app _) ≫ G₂.map (ε y).hom := by
            rw [e₁]; simp only [Category.assoc]
        _ = G₁.map (ε x).inv ≫ θ.hom.app _ ≫ G₂.map (K.map f') ≫ G₂.map (ε y).hom := by
            rw [h]; simp only [Category.assoc]
        _ = _ := by rw [e₂]; simp only [Category.assoc])
  refine strongTransIso_of_mapIso g₁ g₂ η (fun x => ?_)
  have hη : η.hom.app x = G₁.map (ε x).inv ≫ θ.hom.app (K.objPreimage x) ≫ G₂.map (ε x).hom := rfl
  have hε : (ε x).inv.base ≫ (ε x).hom.base = 𝟙 x.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base (ε x).inv_hom_id
  rw [hη, Functor.map_comp, Functor.map_comp, hθ]
  exact (congrArg ((ε x).inv.base ≫ ·) (Category.id_comp (ε x).hom.base)).trans hε

/-- A map `j` from `Q` to the restriction of `W` whose total functor is an equivalence detects
isomorphisms between maps out of `W`. -/
private theorem iso_of_restriction_of_total_isEquivalence {C : Type u} [Category.{v} C] {S : C}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {W Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (j : Q ⟶ (Over.forget S).op.toPseudofunctor.comp W)
    (hj : (Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget W).IsEquivalence)
    {g₁ g₂ : W ⟶ Z}
    (h : Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g₁ ≅
      j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g₂)) :
    Nonempty (g₁ ≅ g₂) := by
  obtain ⟨h⟩ := h
  let K := Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget W
  haveI : K.IsEquivalence := hj
  let M := Functor.isoWhiskerRight (coGrothendieckMapIso h) (compGrothForget Z)
  refine strongTransIso_of_precomp_isEquivalence K g₁ g₂
    ((compGrothForgetWhisker j g₁).symm ≪≫ M ≪≫ compGrothForgetWhisker j g₂) (fun x => ?_)
  have hM : (Pseudofunctor.CoGrothendieck.forget Z).map (M.hom.app x) = 𝟙 x.base.left :=
    congrArg (fun m => ((Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget S).map m))
      (coGrothendieckMapIso_hom_app h x)
  change (Pseudofunctor.CoGrothendieck.forget Z).map
    ((compGrothForgetWhisker j g₁).inv.app x ≫ M.hom.app x ≫
      (compGrothForgetWhisker j g₂).hom.app x) = _
  rw [Functor.map_comp, Functor.map_comp, hM]
  exact (Category.id_comp _).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- A slice inclusion followed by the total comparison is the identity of the total category. -/
private theorem sliceInclusion_totalIso {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, w, 1} F i) :
    ∃ τ : (Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget (sliceExtension F)) ⋙
        sliceExtensionTotalComparison F ≅ 𝟭 F.CoGrothendieck,
      ∀ x, ∃ h, (totalProj F).map (τ.hom.app x) = eqToHom h := by
  obtain ⟨hi1, hi2⟩ := hi
  rcases i with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over S)ᵒᵖ =>
      (show F.obj t ⟶ ((Over.forget S).op.toPseudofunctor.comp (sliceExtension F)).obj t from
        (inclFibre (F := F) t.as.unop.left t.as.unop.hom).toCatHom) := by
    funext t
    exact Cat.Hom.ext (hi1 t.as.unop)
  refine ⟨NatIso.ofComponents (fun x => Iso.refl x) ?_, fun x => ⟨rfl, (totalProj F).map_id x⟩⟩
  intro x y φ
  have h := hi2 (c := y.base.hom) (c' := x.base.hom) φ.base y.fiber
  have h' : (nat φ.base.op.toLoc).hom.toNatTrans.app y.fiber = (isoP φ.base y.fiber).hom := by
    refine h.trans ?_
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.comp_id]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  change ((inclFibre (F := F) x.base.left x.base.hom).map φ.fiber ≫
    (nat φ.base.op.toLoc).hom.toNatTrans.app y.fiber).1 ≫ _ = φ
  rw [h']
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg ((Pseudofunctor.CoGrothendieck.ι F x.base).map φ.fiber ≫ ·)
    (isoP_hom_fac φ.base y.fiber)).trans (ι_map_comp_cartesianLift φ.base φ.fiber)

/-- A morphism that is an `eqToHom`; closed under composition and inverses. -/
private def IsEqTo {D : Type u} [Category.{v} D] {a b : D} (f : a ⟶ b) : Prop :=
  ∃ h, f = eqToHom h

private lemma IsEqTo.comp {D : Type u} [Category.{v} D] {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsEqTo f) (hg : IsEqTo g) : IsEqTo (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', eqToHom_trans _ _⟩

private lemma IsEqTo.of_comp_eq_id {D : Type u} [Category.{v} D] {a b : D} {f : a ⟶ b}
    {g : b ⟶ a} (hf : IsEqTo f) (hfg : f ≫ g = 𝟙 a) : IsEqTo g := by
  obtain ⟨h, rfl⟩ := hf
  subst h
  exact ⟨rfl, (Category.id_comp g).symm.trans hfg⟩

private lemma eq_id_of_eqToHom_comp {D : Type u} [Category.{v} D] {a b : D} (p q : a = b)
    (f : b ⟶ b) (h : eqToHom q = eqToHom p ≫ f) : f = 𝟙 b := by
  subst p
  exact (Category.id_comp f).symm.trans h.symm

/-- Slice inclusions intertwine a map with its slice extension. -/
theorem sliceInclusion_mapIso {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ G)
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, 0, 1} F iF) (hG : IsSliceInclusion.{1, 0, 0, 1} G iG) :
    Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMap α) ≅
      α ≫ iG) := by
  obtain ⟨τF, hτF⟩ := sliceInclusion_totalIso hF
  obtain ⟨τG, hτG⟩ := sliceInclusion_totalIso hG
  haveI := sliceExtensionTotalComparison_isEquivalence G
  let T := sliceExtensionTotalComparison G
  let mF := Pseudofunctor.CoGrothendieck.map iF ⋙ compGrothForget (sliceExtension F)
  let A1 := Functor.isoWhiskerRight (compGrothForgetWhisker iF (sliceExtensionMap α)) T
  let A2 := Functor.isoWhiskerLeft mF (sliceMapE α)
  let A3 := Functor.isoWhiskerRight τF (Pseudofunctor.CoGrothendieck.map α)
  let A4 := Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map α) τG
  let A5 := Functor.isoWhiskerRight (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq α iG))
    (compGrothForget (sliceExtension G) ⋙ T)
  let A : (Pseudofunctor.CoGrothendieck.map (iF ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMap α)) ⋙
        compGrothForget (sliceExtension G)) ⋙ T ≅
      (Pseudofunctor.CoGrothendieck.map (α ≫ iG) ⋙ compGrothForget (sliceExtension G)) ⋙ T :=
    A1 ≪≫ A2 ≪≫ A3 ≪≫ A4.symm ≪≫ A5.symm
  have hA : ∀ x, ∃ h, (totalProj G).map (A.hom.app x) = eqToHom h := by
    intro x
    have h1 : IsEqTo ((totalProj G).map (A1.hom.app x)) :=
      ⟨rfl, (T ⋙ totalProj G).map_id _⟩
    have h2 : IsEqTo ((totalProj G).map (A2.hom.app x)) :=
      sliceMapE_hom_app_vertical α (mF.obj x)
    have h3 : IsEqTo ((totalProj G).map (A3.hom.app x)) := hτF x
    have h4 : IsEqTo ((totalProj G).map (A4.inv.app x)) := by
      refine IsEqTo.of_comp_eq_id (hτG ((Pseudofunctor.CoGrothendieck.map α).obj x)) ?_
      refine ((totalProj G).map_comp _ _).symm.trans ?_
      exact (congrArg (totalProj G).map (τG.hom_inv_id_app _)).trans ((totalProj G).map_id _)
    have h5 : IsEqTo ((totalProj G).map (A5.inv.app x)) := by
      have h0 : IsEqTo ((eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq α iG)).inv.app x) :=
        ⟨_, by rw [eqToIso.inv, eqToHom_app]⟩
      obtain ⟨h0, h0'⟩ := h0
      refine ⟨congrArg (compGrothForget (sliceExtension G) ⋙ T ⋙ totalProj G).obj h0, ?_⟩
      exact (congrArg (compGrothForget (sliceExtension G) ⋙ T ⋙ totalProj G).map h0').trans
        (eqToHom_map _ _)
    have h := h1.comp (h2.comp (h3.comp (h4.comp h5)))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp] at h
    exact h
  refine strongTransIso_of_compGrothForget _ _ (Functor.fullyFaithfulCancelRight T A)
    (fun x => ?_)
  obtain ⟨h, hx⟩ := hA x
  have hn := (sliceExtensionTotalComparisonProjection G).hom.naturality
    ((Functor.fullyFaithfulCancelRight T A).hom.app x)
  rw [Functor.fullyFaithfulCancelRight_hom_app] at hn ⊢
  have hT : (T ⋙ totalProj G).map (T.preimage (A.hom.app x)) = eqToHom h := by
    rw [Functor.comp_map, Functor.map_preimage]; exact hx
  have hP : ∀ B, (sliceExtensionTotalComparisonProjection G).hom.app B = eqToHom B.fiber.2 :=
    fun B => rfl
  erw [hT, hP, hP, eqToHom_trans] at hn
  exact eq_id_of_eqToHom_comp _ _ _ hn

/-- The total functor of a slice inclusion is an equivalence. -/
private theorem sliceInclusion_total_isEquivalence {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, w, 1} F i) :
    (Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget (sliceExtension F)).IsEquivalence := by
  obtain ⟨τ, -⟩ := sliceInclusion_totalIso hi
  haveI := sliceExtensionTotalComparison_isEquivalence F
  haveI := Functor.isEquivalence_of_iso τ.symm
  exact Functor.isEquivalence_of_comp_right _ (sliceExtensionTotalComparison F)

/-- A map from a pseudofunctor `F` on `C/S` to the restriction of a pseudofunctor in groupoids on
`C` extends along a slice inclusion to a map out of the slice extension of `F`. -/
theorem exists_extension_of_sliceInclusion {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}} {V : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, 1}}
    (hV : ∀ U : Cᵒᵖ, IsGroupoid (V.obj ⟨U⟩))
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, w, 1} F i)
    (t : F ⟶ (Over.forget S).op.toPseudofunctor.comp V) :
    ∃ L : sliceExtension F ⟶ V,
      Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L ≅ t) :=
  exists_extension_of_total_isEquivalence hV i (sliceInclusion_total_isEquivalence hi) t

/-- The functor to the total category of the lift to a larger universe of morphisms is an
equivalence. -/
private theorem coGrothendieckCompULift_isEquivalence {C : Type u} [Category.{v} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}) : (coGrothendieckCompULift F).IsEquivalence := by
  obtain ⟨hObj, hMap⟩ := coGrothendieckCompULift_obj_map F
  haveI : (coGrothendieckCompULift F).Faithful := ⟨fun {x y φ ψ} h => by
    have h' := (cancel_epi _).1 ((hMap φ).symm.trans ((congrArg (· ≫ _) h).trans (hMap ψ)))
    obtain ⟨b, f⟩ := φ
    obtain ⟨b', f'⟩ := ψ
    obtain rfl : b = b' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h'
    have h2 := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h').2
    obtain rfl : f = f' := congrArg ULift.down h2
    rfl⟩
  haveI : (coGrothendieckCompULift F).Full := ⟨fun {x y} m => by
    let m' : (⟨x.base, x.fiber⟩ : (F.comp catULift.{1}).CoGrothendieck) ⟶ ⟨y.base, y.fiber⟩ :=
      eqToHom (hObj x).symm ≫ m ≫ eqToHom (hObj y)
    let φ : x ⟶ y := ⟨m'.base, m'.fiber.down⟩
    refine ⟨φ, (cancel_mono (eqToHom (hObj y))).1 ((hMap φ).trans ?_)⟩
    have hm : (⟨φ.base, ULift.up φ.fiber⟩ :
        (⟨x.base, x.fiber⟩ : (F.comp catULift.{1}).CoGrothendieck) ⟶ ⟨y.base, y.fiber⟩) = m' := rfl
    rw [hm]
    simp [m']⟩
  haveI : (coGrothendieckCompULift F).EssSurj :=
    ⟨fun x => ⟨⟨x.base, x.fiber⟩, ⟨eqToIso (hObj ⟨x.base, x.fiber⟩)⟩⟩⟩
  exact {}

set_option backward.isDefEq.respectTransparency false in
/-- The naturality square between the total functor of `j` and that of the slice inclusion `i`,
when `j` agrees with the lift of `i` at every object. -/
private theorem liftedInclusion_total_naturality {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (i : F ⟶ (Over.forget S).op.toPseudofunctor.comp W)
    (j : F.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp (W.comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (W.comp catULift.{1})).map f)
    {x y : F.CoGrothendieck} (φ : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget (W.comp catULift.{1})).map
        (⟨φ.base, ULift.up φ.fiber⟩ :
          (⟨x.base, x.fiber⟩ : (F.comp catULift.{1}).CoGrothendieck) ⟶ ⟨y.base, y.fiber⟩) ≫
      (Pseudofunctor.CoGrothendieck.ι (W.comp catULift.{1}) y.base.left).map
        ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber) =
    (Pseudofunctor.CoGrothendieck.ι (W.comp catULift.{1}) x.base.left).map
        ((e ⟨op x.base⟩).hom.toNatTrans.app x.fiber) ≫
      (⟨((Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget W).map φ).base,
          ULift.up ((Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget W).map φ).fiber⟩ :
        (⟨x.base.left, (i.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩ :
          (W.comp catULift.{1}).CoGrothendieck) ⟶
        ⟨y.base.left, (i.app ⟨op y.base⟩).toFunctor.obj y.fiber⟩) := by
  let f : (⟨op y.base⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op x.base⟩ := φ.base.op.toLoc
  let W' := W.comp catULift.{1}
  let i' := liftStrongTrans.{1} i
  let u : @Quiver.Hom ((F.comp catULift.{1}).obj ⟨op x.base⟩) _ x.fiber
      (((F.comp catULift.{1}).map f).toFunctor.obj y.fiber) := ULift.up φ.fiber
  have h1 : (e ⟨op x.base⟩).hom.toNatTrans.app (((F.comp catULift.{1}).map f).toFunctor.obj y.fiber) ≫
        (i'.naturality f).hom.toNatTrans.app y.fiber =
      (j.naturality f).hom.toNatTrans.app y.fiber ≫
        (W'.map φ.base.left.op.toLoc).toFunctor.map
          ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber) :=
    congrArg (fun m => m.toNatTrans.app y.fiber) (he f)
  have h2 : (j.app ⟨op x.base⟩).toFunctor.map u ≫ (e ⟨op x.base⟩).hom.toNatTrans.app _ =
      (e ⟨op x.base⟩).hom.toNatTrans.app x.fiber ≫ (i'.app ⟨op x.base⟩).toFunctor.map u :=
    (e ⟨op x.base⟩).hom.toNatTrans.naturality u
  have h3 : (i'.app ⟨op x.base⟩).toFunctor.map u ≫ (i'.naturality f).hom.toNatTrans.app y.fiber =
      ULift.up ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
        (i.naturality f).hom.toNatTrans.app y.fiber) := by
    apply ULift.ext
    change (i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
      𝟙 _ ≫ (i.naturality f).hom.toNatTrans.app y.fiber ≫ 𝟙 _ = _
    exact congrArg ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))
  refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  change ((j.app ⟨op x.base⟩).toFunctor.map u ≫ (j.naturality f).hom.toNatTrans.app y.fiber) ≫
      (W'.map φ.base.left.op.toLoc).toFunctor.map ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber) =
    (e ⟨op x.base⟩).hom.toNatTrans.app x.fiber ≫
      ULift.up ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
        (i.naturality f).hom.toNatTrans.app y.fiber)
  rw [← h3]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _))))

/-- A functor between the total categories of two lifts is an equivalence when it agrees, up to
natural isomorphism, with an equivalence between the total categories before lifting. -/
private theorem liftedTotal_isEquivalence {C : Type u} [Category.{v} C] {D : Type w} [Category.{w'} D]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} {W : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (K : (F.comp catULift.{1}).CoGrothendieck ⥤ (W.comp catULift.{1}).CoGrothendieck)
    (K₀ : F.CoGrothendieck ⥤ W.CoGrothendieck) [K₀.IsEquivalence]
    (c : ∀ x : F.CoGrothendieck, K.obj ⟨x.base, x.fiber⟩ ≅ ⟨(K₀.obj x).base, (K₀.obj x).fiber⟩)
    (hc : ∀ {x y : F.CoGrothendieck} (φ : x ⟶ y),
      K.map (⟨φ.base, ULift.up φ.fiber⟩ :
          (⟨x.base, x.fiber⟩ : (F.comp catULift.{1}).CoGrothendieck) ⟶ ⟨y.base, y.fiber⟩) ≫
        (c y).hom = (c x).hom ≫
      (⟨(K₀.map φ).base, ULift.up (K₀.map φ).fiber⟩ :
        (⟨(K₀.obj x).base, (K₀.obj x).fiber⟩ : (W.comp catULift.{1}).CoGrothendieck) ⟶
          ⟨(K₀.obj y).base, (K₀.obj y).fiber⟩)) : K.IsEquivalence := by
  obtain ⟨hF, mF⟩ := coGrothendieckCompULift_obj_map F
  obtain ⟨hW, mW⟩ := coGrothendieckCompULift_obj_map W
  haveI := coGrothendieckCompULift_isEquivalence F
  haveI := coGrothendieckCompULift_isEquivalence W
  have σ : coGrothendieckCompULift F ⋙ K ≅ K₀ ⋙ coGrothendieckCompULift W :=
    NatIso.ofComponents
      (fun x => K.mapIso (eqToIso (hF x)) ≪≫ c x ≪≫ (eqToIso (hW (K₀.obj x))).symm) (by
        intro x y φ
        change K.map ((coGrothendieckCompULift F).map φ) ≫
            K.map (eqToHom (hF y)) ≫ (c y).hom ≫ eqToHom (hW (K₀.obj y)).symm =
          (K.map (eqToHom (hF x)) ≫ (c x).hom ≫ eqToHom (hW (K₀.obj x)).symm) ≫
            (coGrothendieckCompULift W).map (K₀.map φ)
        rw [← Functor.map_comp_assoc, mF φ, Functor.map_comp, Category.assoc, Category.assoc,
          Category.assoc, reassoc_of% (hc φ), ← cancel_mono (eqToHom (hW (K₀.obj y)))]
        simp only [Category.assoc, mW, eqToHom_trans, eqToHom_refl, Category.comp_id,
          eqToHom_trans_assoc, Category.id_comp])
  haveI := Functor.isEquivalence_of_iso σ.symm
  exact Functor.isEquivalence_of_comp_left (coGrothendieckCompULift F) K

/-- Let `j` agree with the lift, to a larger universe of morphisms, of `i` at every object,
naturally. If the total functor of `i` is an equivalence, so is that of `j`. -/
private theorem liftedInclusion_total_isEquivalence {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp W}
    (hi : (Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget W).IsEquivalence)
    (j : F.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp (W.comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (W.comp catULift.{1})).map f) :
    (Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget (W.comp catULift.{1})).IsEquivalence :=
  liftedTotal_isEquivalence
    (Pseudofunctor.CoGrothendieck.map j ⋙ compGrothForget (W.comp catULift.{1}))
    (Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget W)
    (fun x => (Pseudofunctor.CoGrothendieck.ι (W.comp catULift.{1})
      x.base.left).mapIso ((Cat.Hom.toNatIso (e ⟨op x.base⟩)).app x.fiber))
    (fun φ => liftedInclusion_total_naturality i j e he φ)

/-- Let `j` agree with the lift, to a larger universe of morphisms, of a slice inclusion of `F`.
Every map from the lift of `F` to the restriction of a pseudofunctor in groupoids extends along `j`
to the lift of the slice extension of `F`. -/
theorem exists_extension_of_liftedSliceInclusion {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {V : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (hV : ∀ U : Cᵒᵖ, IsGroupoid (V.obj ⟨U⟩))
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    (j : F.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension F).comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
          ((sliceExtension F).comp catULift.{1})).map f)
    (t : F.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp V) :
    ∃ L : (sliceExtension F).comp catULift.{1} ⟶ V,
      Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L ≅ t) :=
  exists_extension_of_total_isEquivalence hV j
    (liftedInclusion_total_isEquivalence (sliceInclusion_total_isEquivalence hi) j e he) t

/-- Let `j` agree with the lift, to a larger universe of morphisms, of a slice inclusion of `F`.
Two maps out of the lift of the slice extension of `F` are isomorphic when their restrictions along
`j` are. -/
theorem iso_of_liftedSliceInclusion_restriction {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    (j : F.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension F).comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
          ((sliceExtension F).comp catULift.{1})).map f)
    {g₁ g₂ : (sliceExtension F).comp catULift.{1} ⟶ Z}
    (h : Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g₁ ≅
      j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g₂)) :
    Nonempty (g₁ ≅ g₂) :=
  iso_of_restriction_of_total_isEquivalence j
    (liftedInclusion_total_isEquivalence (sliceInclusion_total_isEquivalence hi) j e he) h

/-- A lift along the slice inclusion evaluates on absolute tests by the
original functor on the total slice category. The comparison lies over the
specified equality of test schemes and commutes with every test arrow. -/
theorem contact_slice_forget_iso {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (b : sliceExtension F ⟶ V)
    (d : F ⟶ (Over.forget S).op.toPseudofunctor.comp V)
    (e : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) :
    let T := sliceExtensionTotalComparison F
    let B := Pseudofunctor.CoGrothendieck.map b
    let D := T ⋙ Pseudofunctor.CoGrothendieck.map d
    let v := fun x => (⟨(D.obj x).base.left, (D.obj x).fiber⟩ : V.CoGrothendieck)
    ∃ α : ∀ x, v x ≅ B.obj x,
      (∀ x, (α x).hom.base = eqToHom x.fiber.2) ∧
      ∀ {x y} (a : x ⟶ y),
        (Pseudofunctor.CoGrothendieck.Hom.mk (X := v x) (Y := v y)
          (D.map a).base.left (D.map a).fiber) ≫ (α y).hom = (α x).hom ≫ B.map a := by
  intro T B D v
  haveI := sliceExtensionTotalComparison_isEquivalence F
  let I := Pseudofunctor.CoGrothendieck.map i ⋙ compGrothForget (sliceExtension F)
  obtain ⟨τ, hτ⟩ := sliceInclusion_totalIso hi
  let c : T ⋙ I ≅ 𝟭 _ := Functor.fullyFaithfulCancelRight T (Functor.isoWhiskerLeft T τ)
  have hc (x) : (c.hom.app x).base = eqToHom x.fiber.2 := by
    have hn := (sliceExtensionTotalComparisonProjection F).hom.naturality (c.hom.app x)
    obtain ⟨h, hx⟩ := hτ (T.obj x)
    have hT : (T ⋙ totalProj F).map (c.hom.app x) = eqToHom h := by
      unfold c
      rw [Functor.fullyFaithfulCancelRight_hom_app, Functor.comp_map, Functor.map_preimage]
      exact hx
    have hP : ∀ z, (sliceExtensionTotalComparisonProjection F).hom.app z = eqToHom z.fiber.2 :=
      fun z => rfl
    erw [hT, hP, hP, eqToHom_trans] at hn
    exact (cancel_epi (eqToHom ((T ⋙ I).obj x).fiber.2)).mp
      (hn.symm.trans (eqToHom_trans _ _).symm)
  let k := Functor.isoWhiskerRight (coGrothendieckMapIso e).symm (compGrothForget V) ≪≫
    compGrothForgetWhisker i b
  let α : D ⋙ compGrothForget V ≅ B := Functor.isoWhiskerLeft T k ≪≫
    Functor.isoWhiskerRight c B
  refine ⟨fun x => α.app x, ?_, fun {_ _} a => α.hom.naturality a⟩
  intro x
  have hk : (k.hom.app (T.obj x)).base = 𝟙 (T.obj x).base.left := by
    change ((compGrothForget V).map ((coGrothendieckMapIso e).inv.app (T.obj x)) ≫ 𝟙 _).base = _
    rw [Category.comp_id]
    change (((coGrothendieckMapIso e).inv.app (T.obj x)).base).left = _
    have he := congrArg (fun z => z.base) ((coGrothendieckMapIso e).inv_hom_id_app (T.obj x))
    rw [coGrothendieckMapIso_hom_app] at he
    change ((coGrothendieckMapIso e).inv.app (T.obj x)).base ≫ 𝟙 _ = 𝟙 _ at he
    rw [Category.comp_id] at he
    exact congrArg (fun z : (T.obj x).base ⟶ (T.obj x).base => z.left) he
  change (k.hom.app (T.obj x)).base ≫ (c.hom.app x).base = _
  rw [hk]
  exact (Category.id_comp _).trans (hc x)

end HodgeAtoms.Stack

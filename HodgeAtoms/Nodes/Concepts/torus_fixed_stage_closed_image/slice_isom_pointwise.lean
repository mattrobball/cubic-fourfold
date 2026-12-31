module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_aux
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

open Stack.StacksBridge
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-- The stack morphism `h_T ⟶ X₀` associated to a fibre object over `g₀ : T ⟶ S` composes with
the structure morphism `X₀ ⟶ h_S` to the scheme-stack map induced by `g₀`. -/
private theorem slice_yonedaPullback_toBase
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S) (x₀ : F.obj ⟨op (Over.mk g₀)⟩) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T
          (SliceExtension.mk (F := F) g₀ x₀)) X₀.toBase =
      HodgeAtoms.schemeStackMap g₀ := by
  intro X₀
  let s : StackInGroupoids.Hom (Stack.schemeStack T) (Stack.schemeStack S) :=
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T
        (SliceExtension.mk (F := F) g₀ x₀)) X₀.toBase
  obtain ⟨f, hf, _⟩ := Stack.schemeStackHom_representation s
  have hfg : f = g₀ := by
    have h1 := congrArg (fun (η : StackInGroupoids.Hom (Stack.schemeStack T) (Stack.schemeStack S)) =>
      ((η.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as) hf
    change SliceExtension.g ((SliceExtension.pull (F := F) (𝟙 T)).obj
      (SliceExtension.mk (F := F) g₀ x₀)) = 𝟙 T ≫ f at h1
    rw [SliceExtension.pullObj_g, SliceExtension.mk_g, Category.id_comp, Category.id_comp] at h1
    exact h1.symm
  exact hf.trans (congrArg HodgeAtoms.schemeStackMap hfg)

set_option backward.isDefEq.respectTransparency false in
/-- For any stack in groupoids `Z`, the naturality comparison `appCompIso` for the Yoneda pullback
morphism attached to an object `q₀` over `T` agrees, after casting along `mapObj_eq`, with the
composition coherence isomorphism `mapComp` of `Z`. -/
private theorem slice_yonedaPullback_appComp
    {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
    (q₀ : Z.toSchPseudofunctor.obj ⟨op T⟩)
    {D E : Scheme.{u}} (f : E ⟶ D) (a : D ⟶ T)
    (hD : ((Pseudofunctor.yonedaPullbackObj.{u + 1} Z.toSchPseudofunctor T q₀).app
        ⟨op D⟩).toFunctor.obj (mapObj a) =
      (Z.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj q₀)
    (hE : ((Pseudofunctor.yonedaPullbackObj.{u + 1} Z.toSchPseudofunctor T q₀).app
        ⟨op E⟩).toFunctor.obj (mapObj (f ≫ a)) =
      (Z.toSchPseudofunctor.map (f ≫ a).op.toLoc).toFunctor.obj q₀) :
    (eqToIso hE).symm.hom ≫
        (appCompIso (Pseudofunctor.yonedaPullbackObj.{u + 1} Z.toSchPseudofunctor T q₀) f a).hom ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToIso hD).symm.inv =
      (Z.toSchPseudofunctor.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app q₀ := by
  let r : StackInGroupoids.Hom (Stack.schemeStack T) Z :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} Z.toSchPseudofunctor T q₀
  rw [Iso.symm_hom, Iso.symm_inv, eqToIso.inv, eqToIso.hom]
  have hnat : eqToHom (congrArg ((Stack.schemeStack T).toSchPseudofunctor.map f.op.toLoc ≫
        r.app ⟨op E⟩).toFunctor.obj (mapObj_eq a)) ≫
      ((r.naturality f.op.toLoc).hom.toNatTrans).app
        (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op D⟩ from ⟨⟨a⟩⟩) =
      ((r.naturality f.op.toLoc).hom.toNatTrans).app (mapObj a) ≫
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hD) := by
    have h0 := ((r.naturality f.op.toLoc).hom.toNatTrans).naturality
      (eqToHom (mapObj_eq a))
    simpa only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map, eqToHom_map] using h0
  have hval : ((r.naturality f.op.toLoc).hom.toNatTrans).app
      (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op D⟩ from ⟨⟨a⟩⟩) =
      (Z.toSchPseudofunctor.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app q₀ := by
    have h1 := Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app.{u + 1}
      Z.toSchPseudofunctor T q₀ f.op.toLoc
      (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op D⟩ from ⟨⟨a⟩⟩)
    change _ = (Z.toSchPseudofunctor.mapComp' a.op.toLoc f.op.toLoc
      (a.op.toLoc ≫ f.op.toLoc) rfl).hom.toNatTrans.app q₀ at h1
    rw [Pseudofunctor.mapComp'_eq_mapComp] at h1
    exact h1
  rw [appCompIso_hom, Category.assoc, ← hnat, hval, ← Category.assoc, ← Category.assoc,
    eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.id_comp]

private noncomputable def sliceYonedaIso
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S) (x₀ : F.obj ⟨op (Over.mk g₀)⟩)
    (V : Over S) (c : V ⟶ Over.mk g₀) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    let q₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ x₀
    let r : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T q₀
    (SliceExtension.mk (F := F) V.hom ((F.map c.op.toLoc).toFunctor.obj x₀) :
        X₀.X.toSchPseudofunctor.obj ⟨op V.left⟩) ≅
      (r.app ⟨op V.left⟩).toFunctor.obj (mapObj c.left) := by
  intro X₀ q₀ r
  have hV : (r.app ⟨op V.left⟩).toFunctor.obj (mapObj c.left) =
      (X₀.X.toSchPseudofunctor.map c.left.op.toLoc).toFunctor.obj q₀ := by
    rw [mapObj_eq]; rfl
  exact (Stack.isoP (F := F) c x₀ :
      (SliceExtension.mk (F := F) V.hom ((F.map c.op.toLoc).toFunctor.obj x₀) :
          X₀.X.toSchPseudofunctor.obj ⟨op V.left⟩) ≅
        (X₀.X.toSchPseudofunctor.map c.left.op.toLoc).toFunctor.obj q₀) ≪≫
    (eqToIso hV).symm

private lemma slice_pullComp_mk_eq
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S) (x₀ : F.obj ⟨op (Over.mk g₀)⟩)
    {D E : Over S} (f : E ⟶ D) (a : D ⟶ Over.mk g₀) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    let q₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ x₀
    let G := (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor
    (Stack.isoP (F := F) (f ≫ a) x₀ :
        (SliceExtension.mk (F := F) E.hom ((F.map (f ≫ a).op.toLoc).toFunctor.obj x₀) :
            X₀.X.toSchPseudofunctor.obj ⟨op E.left⟩) ≅
          (X₀.X.toSchPseudofunctor.map (f ≫ a).left.op.toLoc).toFunctor.obj q₀).hom ≫
      (X₀.X.toSchPseudofunctor.mapComp a.left.op.toLoc f.left.op.toLoc).hom.toNatTrans.app q₀ =
      ((Stack.inclFibre (F := F) E.left E.hom).mapIso
          ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc f.op.toLoc)).app x₀)).hom ≫
        (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj x₀) :
          (SliceExtension.mk (F := F) E.hom
              ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj x₀)) :
              X₀.X.toSchPseudofunctor.obj ⟨op E.left⟩) ≅
            G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj x₀))).hom ≫
        G.map (Stack.isoP (F := F) a x₀ :
          (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj x₀) :
              X₀.X.toSchPseudofunctor.obj ⟨op D.left⟩) ≅
            (X₀.X.toSchPseudofunctor.map a.left.op.toLoc).toFunctor.obj q₀).hom := by
  intro X₀ q₀ G
  have h0 := pullCompComponent_mk_gen (F := F) (g₀ := g₀) (g₁ := D.hom) (g₂ := E.hom) a f x₀
  rw [← SliceExtension.pullComp_hom_app a.left f.left (SliceExtension.mk (F := F) g₀ x₀)] at h0
  exact h0

private theorem slice_transp_leg
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S) (x₀ : F.obj ⟨op (Over.mk g₀)⟩)
    {D E : Over S} (f : E ⟶ D) (a : D ⟶ Over.mk g₀) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    let q₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ x₀
    let r : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T q₀
    let G : (totalProj F).Fiber D.left ⥤ (totalProj F).Fiber E.left :=
      (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor
    (sliceYonedaIso F hG hS g₀ x₀ E (f ≫ a)).hom ≫
        (appCompIso r f.left a.left).hom ≫
        G.map (sliceYonedaIso F hG hS g₀ x₀ D a).inv =
      ((Stack.inclFibre (F := F) E.left E.hom).mapIso
          ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc f.op.toLoc)).app x₀)).hom ≫
        (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj x₀) :
          SliceExtension.mk (F := F) E.hom
              ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj x₀)) ≅
            G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj x₀))).hom := by
  intro X₀ q₀ r G
  have leg_abstract {C₁ C₂ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂] (G' : C₁ ⥤ C₂)
      {y₁ py₁ qy₁ : C₁} {y₂ py₂ qy₂ ry₂ : C₂}
      (iP : y₁ ≅ py₁) (eP : py₁ ≅ qy₁)
      (iQ : y₂ ≅ py₂) (eQ : py₂ ≅ qy₂)
      (c : qy₂ ≅ G'.obj qy₁) (pComp : py₂ ⟶ G'.obj py₁)
      (m : y₂ ⟶ ry₂) (iF : ry₂ ⟶ G'.obj y₁)
      (happ : eQ.hom ≫ c.hom ≫ G'.map eP.inv = pComp)
      (hcomp : iQ.hom ≫ pComp = m ≫ iF ≫ G'.map iP.hom) :
      (iQ ≪≫ eQ).hom ≫ c.hom ≫ G'.map (iP ≪≫ eP).inv = m ≫ iF := by
    simp only [Iso.trans_hom, Iso.trans_inv, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% happ, reassoc_of% hcomp]
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hD : (r.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) =
      (X₀.X.toSchPseudofunctor.map a.left.op.toLoc).toFunctor.obj q₀ := by
    rw [mapObj_eq]; rfl
  have hE' : (r.app ⟨op E.left⟩).toFunctor.obj (mapObj (f.left ≫ a.left)) =
      (X₀.X.toSchPseudofunctor.map (f.left ≫ a.left).op.toLoc).toFunctor.obj q₀ := by
    rw [mapObj_eq]; rfl
  let iP : SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj x₀) ≅
      (X₀.X.toSchPseudofunctor.map a.left.op.toLoc).toFunctor.obj q₀ :=
    Stack.isoP (F := F) a x₀
  let iQ : SliceExtension.mk (F := F) E.hom ((F.map (f ≫ a).op.toLoc).toFunctor.obj x₀) ≅
      (X₀.X.toSchPseudofunctor.map (f.left ≫ a.left).op.toLoc).toFunctor.obj q₀ :=
    Stack.isoP (F := F) (f ≫ a) x₀
  have heD : sliceYonedaIso F hG hS g₀ x₀ D a = iP ≪≫ (eqToIso hD).symm := rfl
  have heE : sliceYonedaIso F hG hS g₀ x₀ E (f ≫ a) = iQ ≪≫ (eqToIso hE').symm := by
    dsimp only [sliceYonedaIso, Over.comp_left]; rfl
  rw [heD, heE]
  have happ := slice_yonedaPullback_appComp (Z := X₀.X) q₀ f.left a.left hD hE'
  have hGmap : ∀ {x y : X₀.X.toSchPseudofunctor.obj ⟨op D.left⟩} (u : x ⟶ y),
      (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map u = G.map u := fun _ => rfl
  rw [hGmap] at happ
  have hcomp := slice_pullComp_mk_eq F hG hS g₀ x₀ f a
  have hleg := leg_abstract G iP (eqToIso hD).symm iQ (eqToIso hE').symm
    (appCompIso r f.left a.left)
    ((X₀.X.toSchPseudofunctor.mapComp a.left.op.toLoc f.left.op.toLoc).hom.toNatTrans.app q₀)
    ((Stack.inclFibre (F := F) E.left E.hom).mapIso
      ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc f.op.toLoc)).app x₀)).hom
    (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj x₀) :
      SliceExtension.mk (F := F) E.hom
          ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj x₀)) ≅
        G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj x₀))).hom
    happ hcomp
  rw [hleg]
  rfl

private theorem slice_isomPointwise_transp
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S) (y₀ z₀ : F.obj ⟨op (Over.mk g₀)⟩)
    {D E : Over S} (f : E ⟶ D) (a : D ⟶ Over.mk g₀)
    (w : (F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀)
    (w' : (F.map (f ≫ a).op.toLoc).toFunctor.obj y₀ ⟶
      (F.map (f ≫ a).op.toLoc).toFunctor.obj z₀) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    let p₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ y₀
    let t₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ z₀
    let p : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T p₀
    let t : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T t₀
    let Φ (V : Over S) (c : V ⟶ Over.mk g₀)
        (u : (F.map c.op.toLoc).toFunctor.obj y₀ ⟶ (F.map c.op.toLoc).toFunctor.obj z₀) :
        (p.app ⟨op V.left⟩).toFunctor.obj (mapObj c.left) ≅
          (t.app ⟨op V.left⟩).toFunctor.obj (mapObj c.left) :=
      letI : IsGroupoid (F.obj ⟨op V⟩) := hG (op V)
      (sliceYonedaIso F hG hS g₀ y₀ V c).symm ≪≫
        ((Stack.inclFibre (F := F) V.left V.hom).mapIso (asIso u) :
          (SliceExtension.mk (F := F) V.hom ((F.map c.op.toLoc).toFunctor.obj y₀) :
              X₀.X.toSchPseudofunctor.obj ⟨op V.left⟩) ≅
            (SliceExtension.mk (F := F) V.hom ((F.map c.op.toLoc).toFunctor.obj z₀) :
              X₀.X.toSchPseudofunctor.obj ⟨op V.left⟩)) ≪≫
        sliceYonedaIso F hG hS g₀ z₀ V c
    transpIso (α := p) (β := t) f.left (Φ D a w) = Φ E (f ≫ a) w' ↔
      (F.map f.op.toLoc).toFunctor.map w ≫
        (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ =
      (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app y₀ ≫ w' := by
  intro X₀ p₀ t₀ p t Φ
  have combine_legs {C₁ C₂ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂] (G : C₁ ⥤ C₂)
      {y₁ z₁ qy₁ qz₁ : C₁} {y₂ z₂ qy₂ qz₂ ry₂ rz₂ : C₂}
      (ePD : y₁ ≅ qy₁) (eTD : z₁ ≅ qz₁)
      (ePE : y₂ ≅ qy₂) (eTE : z₂ ≅ qz₂)
      (cP : qy₂ ≅ G.obj qy₁) (cT : qz₂ ≅ G.obj qz₁)
      (mY : y₂ ≅ ry₂) (mZ : z₂ ≅ rz₂)
      (iFy : ry₂ ≅ G.obj y₁) (iFz : rz₂ ≅ G.obj z₁)
      (u₀ : y₁ ≅ z₁) (wF : ry₂ ⟶ rz₂)
      (hlegY : ePE.hom ≫ cP.hom ≫ G.map ePD.inv = mY.hom ≫ iFy.hom)
      (hlegZ : eTE.hom ≫ cT.hom ≫ G.map eTD.inv = mZ.hom ≫ iFz.hom)
      (hnat : iFy.hom ≫ G.map u₀.hom = wF ≫ iFz.hom) :
      ePE.hom ≫ (cP.hom ≫ G.map (ePD.symm ≪≫ u₀ ≪≫ eTD).hom ≫ cT.inv) ≫ eTE.inv =
        mY.hom ≫ wF ≫ mZ.inv := by
    have hlegZ_inv : G.map eTD.hom ≫ cT.inv ≫ eTE.inv = iFz.inv ≫ mZ.inv := by
      have h1 : (eTE ≪≫ cT ≪≫ G.mapIso eTD.symm).hom = (mZ ≪≫ iFz).hom := by
        simpa [Category.assoc] using hlegZ
      simpa [Category.assoc] using congrArg Iso.inv (Iso.ext h1)
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% hlegY, hlegZ_inv, reassoc_of% hnat, Iso.hom_inv_id_assoc]
  have conj_hom_inv {C : Type (u + 1)} [Category.{u} C] {a₁ a₂ b₁ b₂ : C}
      (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (u : a₁ ≅ a₂) :
      e₁.hom ≫ (e₁.symm ≪≫ u ≪≫ e₂).hom ≫ e₂.inv = u.hom := by simp
  have conj_inv_hom {C : Type (u + 1)} [Category.{u} C] {a₁ a₂ b₁ b₂ : C}
      (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (g : b₁ ⟶ b₂) :
      e₁.inv ≫ (e₁.hom ≫ g ≫ e₂.inv) ≫ e₂.hom = g := by simp
  have functor_map_heq {C₁ C₂ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂]
      (G₁ G₂ : C₁ ⥤ C₂) (hG : G₁ = G₂) {x y : C₁} (u : x ⟶ y) :
      G₁.map u ≍ G₂.map u := by subst hG; rfl
  have htransp_conj :
      (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a)).hom ≫
        (transpIso (α := p) (β := t) f.left (Φ D a w)).hom ≫
        (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a)).inv =
      (Stack.inclFibre (F := F) E.left E.hom).map
        ((F.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app y₀ ≫
          (F.map f.op.toLoc).toFunctor.map w ≫
          (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀) := by
    rw [transpIso_hom]
    let G : (totalProj F).Fiber D.left ⥤ (totalProj F).Fiber E.left :=
      (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor
    have hGeq : SliceExtension.pull (F := F) f.left = G := rfl
    have hGmap : ∀ {x y : X₀.X.toSchPseudofunctor.obj ⟨op D.left⟩} (u : x ⟶ y),
        (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map u = G.map u := fun _ => rfl
    have hcomp_eq : ∀ {x y z : X₀.X.toSchPseudofunctor.obj ⟨op E.left⟩} (u : x ⟶ y) (v : y ⟶ z),
        @CategoryStruct.comp (X₀.X.toSchPseudofunctor.obj ⟨op E.left⟩) _ x y z u v =
          @CategoryStruct.comp ((totalProj F).Fiber E.left) _ x y z u v := fun _ _ => rfl
    have hnat_G :
        (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj y₀) :
          SliceExtension.mk (F := F) E.hom
              ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj y₀)) ≅
            G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj y₀))).hom ≫
          G.map ((Stack.inclFibre (F := F) D.left D.hom).map w) =
        (Stack.inclFibre (F := F) E.left E.hom).map ((F.map f.op.toLoc).toFunctor.map w) ≫
          (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj z₀) :
            SliceExtension.mk (F := F) E.hom
                ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj z₀)) ≅
              G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj z₀))).hom := by
      have h0 := isoP_hom_inducedPull_inclMap (F := F) f w
      have hmap : (SliceExtension.pull (F := F) f.left).map
            ((Stack.inclFibre (F := F) D.left D.hom).map w :
              SliceExtension.mk (F := F) D.hom _ ⟶ SliceExtension.mk (F := F) D.hom _) =
          G.map ((Stack.inclFibre (F := F) D.left D.hom).map w) :=
        eq_of_heq (functor_map_heq _ _ hGeq ((Stack.inclFibre (F := F) D.left D.hom).map w))
      exact (congrArg ((Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj y₀)).hom ≫ ·)
        hmap).symm.trans h0
    let mY := (Stack.inclFibre (F := F) E.left E.hom).mapIso
      ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc f.op.toLoc)).app y₀)
    let mZ := (Stack.inclFibre (F := F) E.left E.hom).mapIso
      ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc f.op.toLoc)).app z₀)
    let : IsGroupoid (F.obj ⟨op D⟩) := hG (op D)
    let u₀ := (Stack.inclFibre (F := F) D.left D.hom).mapIso (asIso w)
    have hΦ_eq : ((Φ D a w).hom :
          ((p.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) : (totalProj F).Fiber D.left) ⟶
            (t.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left)) =
        ((sliceYonedaIso F hG hS g₀ y₀ D a).symm ≪≫ u₀ ≪≫
          sliceYonedaIso F hG hS g₀ z₀ D a).hom := rfl
    have hΦ_hom :
        (X₀.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map (Φ D a w).hom =
        G.map ((sliceYonedaIso F hG hS g₀ y₀ D a).symm ≪≫ u₀ ≪≫
          sliceYonedaIso F hG hS g₀ z₀ D a).hom :=
      (hGmap (Φ D a w).hom).trans (congrArg G.map hΦ_eq)
    rw [hcomp_eq, hcomp_eq, hΦ_hom]
    have h1 := combine_legs G
      (sliceYonedaIso F hG hS g₀ y₀ D a) (sliceYonedaIso F hG hS g₀ z₀ D a)
      (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a)) (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a))
      (appCompIso p f.left a.left) (appCompIso t f.left a.left)
      mY mZ
      (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj y₀) :
        SliceExtension.mk (F := F) E.hom
            ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj y₀)) ≅
          G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj y₀)))
      (Stack.isoP (F := F) f ((F.map a.op.toLoc).toFunctor.obj z₀) :
        SliceExtension.mk (F := F) E.hom
            ((F.map f.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj z₀)) ≅
          G.obj (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj z₀)))
      u₀
      ((Stack.inclFibre (F := F) E.left E.hom).map ((F.map f.op.toLoc).toFunctor.map w))
      (slice_transp_leg F hG hS g₀ y₀ f a)
      (slice_transp_leg F hG hS g₀ z₀ f a)
      hnat_G
    have hR : mY.hom ≫
        (Stack.inclFibre (F := F) E.left E.hom).map ((F.map f.op.toLoc).toFunctor.map w) ≫
        mZ.inv =
        (Stack.inclFibre (F := F) E.left E.hom).map
          ((F.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app y₀ ≫
            (F.map f.op.toLoc).toFunctor.map w ≫
            (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀) := by
      change (Stack.inclFibre (F := F) E.left E.hom).map
            ((F.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app y₀) ≫
          (Stack.inclFibre (F := F) E.left E.hom).map ((F.map f.op.toLoc).toFunctor.map w) ≫
          (Stack.inclFibre (F := F) E.left E.hom).map
            ((F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀) = _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact h1.trans hR
  have hiff_hom : transpIso (α := p) (β := t) f.left (Φ D a w) = Φ E (f ≫ a) w' ↔
      (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a)).hom ≫
        (transpIso (α := p) (β := t) f.left (Φ D a w)).hom ≫
        (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a)).inv =
      (Stack.inclFibre (F := F) E.left E.hom).map w' := by
    let : IsGroupoid (F.obj ⟨op E⟩) := hG (op E)
    constructor
    · intro h
      rw [h]
      exact conj_hom_inv
        (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a))
        (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a))
        ((Stack.inclFibre (F := F) E.left E.hom).mapIso (asIso w'))
    · intro h
      apply Iso.ext
      have h1 := congrArg (fun m =>
        (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a)).inv ≫ m ≫
        (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a)).hom) h
      exact (conj_inv_hom
        (sliceYonedaIso F hG hS g₀ y₀ E (f ≫ a))
        (sliceYonedaIso F hG hS g₀ z₀ E (f ≫ a)) _).symm.trans h1
  rw [hiff_hom, htransp_conj]
  constructor
  · intro h
    have h1 := (Stack.inclFibre (F := F) E.left E.hom).map_injective h
    have h2 := congrArg ((F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app y₀ ≫ ·) h1
    erw [← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp] at h2
    exact h2
  · intro h
    apply congrArg (Stack.inclFibre (F := F) E.left E.hom).map
    erw [h, ← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]

/-- Given two objects in the fibre of a slice fppf stack over a morphism `g₀ : T ⟶ S`, the
corresponding stack morphisms `p, t : h_T ⟶ X₀` share the same map to the base `h_S`, and
lifts of a slice morphism `a : D ⟶ (T, g₀)` to the pointwise isomorphism presheaf `Isom(p, t)`
are naturally in bijection with fibre morphisms between the pullbacks of the two objects along `a`. -/
theorem slice_isomPointwise_equiv
    {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g₀ : T ⟶ S)
    (y₀ z₀ : F.obj ⟨op (Over.mk g₀)⟩) :
    let X₀ := Stack.StackOver.ofSlice F hG hS
    ∃ (p t : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X),
      Pseudofunctor.StrongTrans.vcomp p X₀.toBase =
        Pseudofunctor.StrongTrans.vcomp t X₀.toBase ∧
      let I := isomPointwise p t
      let q := isomPointwiseToBase p t
      let L (D : Over S) (a : D ⟶ Over.mk g₀) :=
        {m : yoneda.obj D.left ⟶ I // m ≫ q = yoneda.map a.left}
      ∃ ψ : ∀ (D : Over S) (a : D ⟶ Over.mk g₀),
        ((F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀) ≃ L D a,
        ∀ {D E : Over S} (f : E ⟶ D) (a : D ⟶ Over.mk g₀)
          (w : (F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀)
          (w' : (F.map (f ≫ a).op.toLoc).toFunctor.obj y₀ ⟶
            (F.map (f ≫ a).op.toLoc).toFunctor.obj z₀),
          yoneda.map f.left ≫ (ψ D a w).val = (ψ E (f ≫ a) w').val ↔
            (F.map f.op.toLoc).toFunctor.map w ≫
              (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ =
            (F.mapComp a.op.toLoc f.op.toLoc).inv.toNatTrans.app y₀ ≫ w' := by
  intro X₀
  let p₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ y₀
  let t₀ : X₀.X.toSchPseudofunctor.obj ⟨op T⟩ := SliceExtension.mk (F := F) g₀ z₀
  let p : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T p₀
  let t : StackInGroupoids.Hom (Stack.schemeStack T) X₀.X :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} X₀.X.toSchPseudofunctor T t₀
  have hpt : Pseudofunctor.StrongTrans.vcomp p X₀.toBase =
      Pseudofunctor.StrongTrans.vcomp t X₀.toBase :=
    (slice_yonedaPullback_toBase F hG hS g₀ y₀).trans
      (slice_yonedaPullback_toBase F hG hS g₀ z₀).symm
  refine ⟨p, t, hpt, ?_⟩
  let I := isomPointwise p t
  let q := isomPointwiseToBase p t
  let L (D : Over S) (a : D ⟶ Over.mk g₀) :=
    {m : yoneda.obj D.left ⟶ I // m ≫ q = yoneda.map a.left}
  have conj_hom_inv {C : Type (u + 1)} [Category.{u} C] {a₁ a₂ b₁ b₂ : C}
      (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (f : a₁ ≅ a₂) :
      e₁.hom ≫ (e₁.symm ≪≫ f ≪≫ e₂).hom ≫ e₂.inv = f.hom := by simp
  have conj_inv_hom {C : Type (u + 1)} [Category.{u} C] {a₁ a₂ b₁ b₂ : C}
      (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (g : b₁ ⟶ b₂) :
      e₁.inv ≫ (e₁.hom ≫ g ≫ e₂.inv) ≫ e₂.hom = g := by simp
  let Φ (D : Over S) (a : D ⟶ Over.mk g₀)
      (w : (F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀) :
      (p.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) ≅
        (t.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) :=
    letI : IsGroupoid (F.obj ⟨op D⟩) := hG (op D)
    (sliceYonedaIso F hG hS g₀ y₀ D a).symm ≪≫
      ((Stack.inclFibre (F := F) D.left D.hom).mapIso (asIso w) :
        (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj y₀) :
            X₀.X.toSchPseudofunctor.obj ⟨op D.left⟩) ≅
          (SliceExtension.mk (F := F) D.hom ((F.map a.op.toLoc).toFunctor.obj z₀) :
            X₀.X.toSchPseudofunctor.obj ⟨op D.left⟩)) ≪≫
      sliceYonedaIso F hG hS g₀ z₀ D a
  let Φ_inv (D : Over S) (a : D ⟶ Over.mk g₀)
      (i : (p.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) ≅
        (t.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left)) :
      (F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀ :=
    (Stack.inclFibre (F := F) D.left D.hom).preimage
      ((sliceYonedaIso F hG hS g₀ y₀ D a).hom ≫ i.hom ≫ (sliceYonedaIso F hG hS g₀ z₀ D a).inv)
  let eFib (D : Over S) (a : D ⟶ Over.mk g₀) :
      ((F.map a.op.toLoc).toFunctor.obj y₀ ⟶ (F.map a.op.toLoc).toFunctor.obj z₀) ≃
        ((p.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) ≅
          (t.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left)) :=
    { toFun := Φ D a
      invFun := Φ_inv D a
      left_inv := fun w => by
        let : IsGroupoid (F.obj ⟨op D⟩) := hG (op D)
        have hEq : (sliceYonedaIso F hG hS g₀ y₀ D a).hom ≫ (Φ D a w).hom ≫
            (sliceYonedaIso F hG hS g₀ z₀ D a).inv =
            (Stack.inclFibre (F := F) D.left D.hom).map w :=
          conj_hom_inv (sliceYonedaIso F hG hS g₀ y₀ D a) (sliceYonedaIso F hG hS g₀ z₀ D a)
            ((Stack.inclFibre (F := F) D.left D.hom).mapIso (asIso w))
        apply (Stack.inclFibre (F := F) D.left D.hom).map_injective
        exact (Functor.map_preimage (Stack.inclFibre (F := F) D.left D.hom) _).trans hEq
      right_inv := fun i => by
        let : IsGroupoid (F.obj ⟨op D⟩) := hG (op D)
        apply Iso.ext
        have h1 : (Φ D a (Φ_inv D a i)).hom =
            (sliceYonedaIso F hG hS g₀ y₀ D a).inv ≫
              (Stack.inclFibre (F := F) D.left D.hom).map
                ((Stack.inclFibre (F := F) D.left D.hom).preimage
                  ((sliceYonedaIso F hG hS g₀ y₀ D a).hom ≫ i.hom ≫
                    (sliceYonedaIso F hG hS g₀ z₀ D a).inv)) ≫
              (sliceYonedaIso F hG hS g₀ z₀ D a).hom := rfl
        rw [h1, Functor.map_preimage]
        exact conj_inv_hom (sliceYonedaIso F hG hS g₀ y₀ D a)
          (sliceYonedaIso F hG hS g₀ z₀ D a) i.hom }
  let eYon (D : Over S) (a : D ⟶ Over.mk g₀) :
      ((p.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left) ≅
        (t.app ⟨op D.left⟩).toFunctor.obj (mapObj a.left)) ≃ L D a :=
    { toFun := fun i =>
        ⟨(yonedaEquiv (F := I)).symm ⟨a.left, i⟩, by
          rw [yonedaEquiv_symm_naturality_right]
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, isomPointwiseToBase_app, yonedaEquiv_yoneda_map]⟩
      invFun := fun m =>
        have hm : (yonedaEquiv m.val).1 = a.left := by
          have h1 := congrArg yonedaEquiv m.property
          rw [yonedaEquiv_comp, isomPointwiseToBase_app, yonedaEquiv_yoneda_map] at h1
          exact h1
        cast (congrArg (fun r => (p.app ⟨op D.left⟩).toFunctor.obj (mapObj r) ≅
          (t.app ⟨op D.left⟩).toFunctor.obj (mapObj r)) hm) (yonedaEquiv m.val).2
      left_inv := fun i => by
        have h1 : yonedaEquiv (F := I) ((yonedaEquiv (F := I)).symm ⟨a.left, i⟩) = ⟨a.left, i⟩ :=
          Equiv.apply_symm_apply (yonedaEquiv (F := I)) ⟨a.left, i⟩
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        have h2 : (yonedaEquiv (F := I) ((yonedaEquiv (F := I)).symm ⟨a.left, i⟩)).2 ≍ i := by
          rw [h1]
        exact h2
      right_inv := fun m => by
        apply Subtype.ext
        apply (yonedaEquiv (F := I)).injective
        rw [Equiv.apply_symm_apply]
        have hm : (yonedaEquiv m.val).1 = a.left := by
          have h1 := congrArg yonedaEquiv m.property
          rw [yonedaEquiv_comp, isomPointwiseToBase_app, yonedaEquiv_yoneda_map] at h1
          exact h1
        exact Sigma.ext hm.symm (cast_heq _ _) }
  let ψ (D : Over S) (a : D ⟶ Over.mk g₀) := (eFib D a).trans (eYon D a)
  refine ⟨ψ, ?_⟩
  intro D E f a w w'
  have hYon_iff : yoneda.map f.left ≫ (ψ D a w).val = (ψ E (f ≫ a) w').val ↔
      transpIso (α := p) (β := t) f.left (Φ D a w) = Φ E (f ≫ a) w' := by
    have hL : (ψ D a w).val = (yonedaEquiv (F := I)).symm ⟨a.left, Φ D a w⟩ := rfl
    have hR : (ψ E (f ≫ a) w').val =
        (yonedaEquiv (F := I)).symm ⟨(f ≫ a).left, Φ E (f ≫ a) w'⟩ := rfl
    rw [hL, hR, yonedaEquiv_symm_naturality_left, isomPointwise_map_apply]
    constructor
    · intro h
      have h' := (yonedaEquiv (F := I)).symm.injective h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · intro h
      exact congrArg (yonedaEquiv (F := I)).symm (Sigma.ext rfl (heq_of_eq h))
  exact hYon_iff.trans (slice_isomPointwise_transp F hG hS g₀ y₀ z₀ f a w w')

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_1
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r









/-- For a strict slice action of a group scheme on a category-valued pseudofunctor on
S-schemes, let `a₁`, `a₂`, and `a₂'` be identified with the chosen pullbacks of `a₀`
along `h`, of `a₁` along `h'`, and of `a₀` along `h' ≫ h`, respectively. Let
`φ : a₂' ⟶ a₂` be the pullback-composition comparison under these identifications.
Take compatible group points `g₀`, `g₁`, `g₂`, and `g₂'` along the three pullbacks
and along the base map of `φ`.

Write `b₀`, `b₁`, `b₂`, and `b₂'` for the acted objects. Given identifications
of the three pullbacks of the acted objects with `b₁`, `b₂`, and `b₂'`, two
paths from `b₂'` to the iterated pullback of `b₀` agree. One transports `b₂'`
to the composite pullback of `b₀` and applies its pullback-composition comparison.
The other acts on `φ` to reach `b₂`, transports to the pullback of `b₁` along
`h'`, and applies the pullback along `h'` of the transport from `b₁` to the
pullback of `b₀` along `h`. -/
theorem StrictSliceGroupAction.fiber_pullComp_of_eq {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F)
    {V₀ V₁ V₂ : Scheme.{u}} (h : V₁ ⟶ V₀) (h' : V₂ ⟶ V₁)
    (a₀ : (Nodes.def.stack_layer.slice_extension.totalProj F).Fiber V₀)
    {a₁ : (totalProj F).Fiber V₁}
    {a₂ a₂' : (totalProj F).Fiber V₂}
    (ha₁ : a₁ = (SliceExtension.pull h).obj a₀)
    (ha₂ : a₂ = (SliceExtension.pull h').obj a₁)
    (ha₂' : a₂' = (SliceExtension.pull (h' ≫ h)).obj a₀)
    (φ : a₂' ⟶ a₂)
    (g₀ : (yonedaGrp.obj T).obj (op a₀.1.base))
    (g₁ : (yonedaGrp.obj T).obj (op a₁.1.base))
    (g₂ : (yonedaGrp.obj T).obj (op a₂.1.base))
    (g₂' : (yonedaGrp.obj T).obj (op a₂'.1.base))
    (hφ_g : (yonedaGrp.obj T).map φ.1.base.op g₂ = g₂')
    (hph : HEq ((yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom a₀.2.symm) (by
          rcases a₀ with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₀ at hleft; subst U
          change (h ≫ eqToHom (rfl : V₀ = V₀)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj a₀).1.base ⟶ a₀.1.base).op g₀) g₁)
    (hph' : HEq ((yonedaGrp.obj T).map
        (Over.homMk (h' ≫ eqToHom a₁.2.symm) (by
          rcases a₁ with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₁ at hleft; subst U
          change (h' ≫ eqToHom (rfl : V₁ = V₁)) ≫ fU = h' ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h').obj a₁).1.base ⟶ a₁.1.base).op g₁) g₂)
    (hpcomp : HEq ((yonedaGrp.obj T).map
        (Over.homMk ((h' ≫ h) ≫ eqToHom a₀.2.symm) (by
          rcases a₀ with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₀ at hleft; subst U
          change ((h' ≫ h) ≫ eqToHom (rfl : V₀ = V₀)) ≫ fU = (h' ≫ h) ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull (h' ≫ h)).obj a₀).1.base ⟶ a₀.1.base).op g₀) g₂')
    (hφ_eq : HEq φ.1 (SliceExtension.pullCompComponent h h' a₀).hom.1)
    (e₁ : (SliceExtension.pull h).obj (act.fiberObj a₀ g₀) = act.fiberObj a₁ g₁)
    (e₂ : (SliceExtension.pull h').obj (act.fiberObj a₁ g₁) = act.fiberObj a₂ g₂)
    (e₃ : (SliceExtension.pull (h' ≫ h)).obj (act.fiberObj a₀ g₀) = act.fiberObj a₂' g₂') :
    eqToHom e₃.symm ≫
        (SliceExtension.pullCompComponent h h' (act.fiberObj a₀ g₀)).hom =
      act.fiberMap φ hφ_g ≫ eqToHom e₂.symm ≫
        (Nodes.def.stack_layer.slice_extension.SliceExtension.pull h').map (eqToHom e₁.symm) := by
  subst ha₁; subst ha₂; subst ha₂'
  have hph0 := eq_of_heq hph
  have hph'0 := eq_of_heq hph'
  have hpcomp0 := eq_of_heq hpcomp
  have hφ_val : φ.1 = (SliceExtension.pullCompComponent h h' a₀).hom.1 := eq_of_heq hφ_eq
  have hcomp_g :
      (yonedaGrp.obj T).map (SliceExtension.pullCompComponent h h' a₀).hom.1.base.op g₂ = g₂' := by
    rw [← congrArg (fun k => k.base) hφ_val]
    exact hφ_g
  have hact_eq : act.fiberMap φ hφ_g =
      act.fiberMap (SliceExtension.pullCompComponent h h' a₀).hom hcomp_g := by
    apply SliceExtension.hom_ext
    exact act.totalMap_congr hφ_val hφ_g hcomp_g
  have hcomp := act.fiber_pullComp h h' a₀ hcomp_g hph0 hph'0 hpcomp0
  have hmove : ∀ (G : (totalProj F).Fiber V₁ ⥤ (totalProj F).Fiber V₂)
      {z₁ z₂ : (totalProj F).Fiber V₁}
      {y₁ y₂ y₃ : (totalProj F).Fiber V₂}
      (e₁ : z₁ = z₂) (e₂ : G.obj z₂ = y₂) (e₃ : y₁ = y₃)
      {f f' : y₃ ⟶ y₂} (hf : f = f') (g : y₁ ⟶ G.obj z₁),
      eqToHom e₃ ≫ f = g ≫ G.map (eqToHom e₁) ≫ eqToHom e₂ →
      eqToHom e₃.symm ≫ g = f' ≫ eqToHom e₂.symm ≫ G.map (eqToHom e₁.symm) := by
    intro G z₁ z₂ y₁ y₂ y₃ e₁ e₂ e₃ f f' hf g h
    subst hf; subst e₁; subst e₂; subst e₃; simpa using h.symm
  exact hmove (SliceExtension.pull h') e₁ e₂ e₃ hact_eq.symm _ hcomp

/-- The second component of `(T ×_S StackOver.ofSlice F).mapComp u v` agrees heterogeneously
with `SliceExtension.pullCompComponent` in the total category. -/
theorem sliceExtension_twoFibreProduct_mapComp_snd_heq {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V₀ ⟶ V₁) (v : V₁ ⟶ V₂)
    (x : (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V₀) :
    HEq (((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.mapComp u
        v).hom.toNatTrans.app x).snd.1
      (SliceExtension.pullCompComponent u.as.unop v.as.unop x.snd).hom.1 := by
  have inner : ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension F).mapComp u v).hom.toNatTrans.app x.snd =
      (SliceExtension.pullCompComponent u.as.unop v.as.unop x.snd).hom := by
    simp only [HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension,
      LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans]
    exact SliceExtension.pullComp_hom_app u.as.unop v.as.unop x.snd
  have snd_eq' :=
    ((twoFibreProductMapComp_app.{u, u + 1} (schemeOverStack T.X).toBase
      (StackOver.ofSlice F hG hS).toBase u.as v.as x).2.1).trans inner
  exact heq_of_eq (congrArg Subtype.val snd_eq')





end HodgeAtoms

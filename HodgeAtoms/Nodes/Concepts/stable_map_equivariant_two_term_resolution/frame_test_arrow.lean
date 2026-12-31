module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_system

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_effect
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_functions.api

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_effect.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) X}
    (D : FrameTestSystem z e H A v)

set_option backward.isDefEq.respectTransparency false in
/-- A change of comparison schemes over a map of represented presheaves with the indicated postcomposition formula. -/
structure FrameTestArrow
    (i j : I) (g : yoneda.obj (A i) ⟶ yoneda.obj (A j))
    (β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨g.app (op T) p⟩⟩)
    (f : D.W i ⟶ D.W j) : Prop where
  effect : ∃ (k : A i ⟶ A j) (b : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩),
      yoneda.map k = g ∧ FrameTestEffect D i j k b f ∧ ∀ T p, b T p ≍ β T p

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism over a map of represented presheaves induces an equivariant cartesian test arrow over that map. -/
theorem frameTestArrowMap
    (i j : I) (g : yoneda.obj (A i) ⟶ yoneda.obj (A j))
    (α : (show (schemeStack (A i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from v i) ≅
      ofPresheafHom g ≫ v j) :
    ∃ f : D.W i ⟶ D.W j,
      IsPullback f.left (D.π i).left (D.π j).left (yoneda.preimage g) ∧ IsModHom H.X f ∧
      FrameTestArrow D i j g (fun T p => (z.app ⟨op T⟩).toFunctor.map
        ((α.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩)) f := by
  obtain ⟨f,b,hp,hm,he,hb⟩ := frameTestMappedEffect D i j g α _ (yoneda.map_preimage g).symm
  exact ⟨f,hp,hm,⟨_,b,yoneda.map_preimage g,he,hb⟩⟩

variable {D} {i j n : I} {g : yoneda.obj (A i) ⟶ yoneda.obj (A j)}
    {β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨g.app (op T) p⟩⟩} {f : D.W i ⟶ D.W j}

set_option backward.isDefEq.respectTransparency false in
/-- Two changes over the same map with the same effect on isomorphisms agree. -/
theorem frameTestArrowUnique
    {u : D.W i ⟶ D.W j} (hf : FrameTestArrow D i j g β f)
    (hu : FrameTestArrow D i j g β u) : f = u := by
  obtain ⟨k,b,hk,hb,he⟩ := hf.effect
  obtain ⟨l,c,hl,hc,he'⟩ := hu.effect
  have h : k = l := yoneda.map_injective (hk.trans hl.symm)
  subst l
  have hbc : b = c := funext fun T => funext fun p => eq_of_heq ((he T p).trans (he' T p).symm)
  subst c
  exact frameTestUnique hb hc

set_option backward.isDefEq.respectTransparency false in
/-- The effect of a comparison scheme map can be specified using any equal presheaf map and pointwise equal postcomposition formula. -/
theorem frameTestArrowCongr
    {g' : yoneda.obj (A i) ⟶ yoneda.obj (A j)} {β' : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨g'.app (op T) p⟩⟩}
    (hf : FrameTestArrow D i j g β f) (hg : g = g') (he : ∀ T p, β T p ≍ β' T p) :
    FrameTestArrow D i j g' β' f := by
  obtain ⟨k,b,hk,hb,h⟩ := hf.effect
  exact ⟨k,b,hk.trans hg,hb,fun T p => (h T p).trans (he T p)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Composing changes of comparison schemes composes the postcomposition formulas at the corresponding points. -/
theorem frameTestArrowComp
    {l : yoneda.obj (A j) ⟶ yoneda.obj (A n)} {β₂ : ∀ (T : Scheme.{0}) (p : T ⟶ A j),
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v n).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨l.app (op T) p⟩⟩}
    {u : D.W j ⟶ D.W n} (hf : FrameTestArrow D i j g β f)
    (hu : FrameTestArrow D j n l β₂ u) :
    FrameTestArrow D i n (g ≫ l) (fun T p => β T p ≫ β₂ T (g.app (op T) p)) (f ≫ u) := by
  obtain ⟨k,b,hk,hb,he⟩ := hf.effect
  obtain ⟨k',c,hl,hc,he'⟩ := hu.effect
  subst g l
  have hb' : b = β := funext fun T => funext fun p => eq_of_heq (he T p)
  have hc' : c = β₂ := funext fun T => funext fun p => eq_of_heq (he' T p)
  subst β β₂
  let m (T : Scheme.{0}) (p : T ⟶ A i) := (b T p ≫ c T (p ≫ k)) ≫
    eqToHom (congrArg (fun a => (((v n).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩)
      (Category.assoc p k k'))
  have hm (T : Scheme.{0}) (p : T ⟶ A i) : m T p ≍ (b T p ≫ c T (p ≫ k)) := by
    unfold m
    exact comp_eqToHom_heq _ _
  exact ⟨k ≫ k',m,yoneda.map_comp k k',frameTestEffectComp hb hc rfl
    (fun T p => (hm T p).symm),hm⟩

end HodgeAtoms

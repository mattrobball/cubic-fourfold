module
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
public noncomputable section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
universe w u v t
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (j : V ⟶ U)
    [∀ X : Over U, HasWeakSheafify ((J.over U).over X) (Type w)]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective (Type w)]
    [∀ X : Over V, HasWeakSheafify ((J.over V).over X) (Type w)]
    [∀ X : Over V, ((J.over V).over X).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B}


theorem transposedTotalSection_ext (T : Over V)
    (x : sliceQuotientObjects (J.over U) A B d ((Over.map j).obj T))
    {y : (abelianQuotientStack (J.over U) A B d).CoGrothendieck}
    (f g : Pseudofunctor.CoGrothendieck.mk ((Over.map j).obj T) x ⟶ y)
    (hb : f.base = g.base)
    {A' B' : Sheaf (J.over V) AddCommGrpCat.{w}} {d' : A' ⟶ B'}
    (a : sliceQuotientObjects (J.over V) A' B' d' T)
    (gen : ∀ W : Over T, a.torsor.sheaf.obj.obj (op W) →
      x.torsor.sheaf.obj.obj (op ((overMapSliceForward j T).obj W)))
    (h : ∀ (W : Over T) (p : a.torsor.sheaf.obj.obj (op W)),
      HEq (f.fiber.toIso.hom.hom.hom.app (op ((overMapSliceForward j T).obj W)) (gen W p))
        (g.fiber.toIso.hom.hom.hom.app (op ((overMapSliceForward j T).obj W)) (gen W p))) :
    f = g := by
  obtain ⟨b, f⟩ := f
  obtain ⟨b', g⟩ := g
  change b = b' at hb
  subst b'
  let L := overmapFunctor J j A B d T
  haveI : L.IsEquivalence := by
    have hi := abelianQuotientStackOverMapRestriction_app_isEquivalence J j A B d T
    rwa [abelianQuotientStackOverMapRestriction_app_toFunctor] at hi
  have he : f = g := by
    apply L.map_injective
    exact sliceQuotient_hom_ext_of_local (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} j).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} j).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} j).map d) T _
      (sliceQuotient_sections_local (J.over V) A' B' d' T a)
      (fun W p => overmapOfSection J j A B d T x W (gen W p))
      (fun W p => eq_of_heq (h W p))
  cases he
  rfl

end
end HodgeAtoms.Stack.CotangentLocal

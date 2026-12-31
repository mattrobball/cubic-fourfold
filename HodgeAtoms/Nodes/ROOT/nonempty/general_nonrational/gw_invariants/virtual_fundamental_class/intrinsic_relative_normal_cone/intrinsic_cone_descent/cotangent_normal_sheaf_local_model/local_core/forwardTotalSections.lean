module
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack.CotangentLocal
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {x y : (abelianQuotientStack J A B d).CoGrothendieck}

set_option backward.isDefEq.respectTransparency false in
theorem quotientTotalSection_ext
    (f g : x ⟶ y) (hb : f.base = g.base)
    (a : sliceQuotientObjects J A B d x.base)
    (gen : ∀ W : Over x.base, a.torsor.sheaf.obj.obj (op W) →
      x.fiber.torsor.sheaf.obj.obj (op W))
    (h : ∀ (W : Over x.base) (p : a.torsor.sheaf.obj.obj (op W)),
      HEq (f.fiber.toIso.hom.hom.hom.app (op W) (gen W p))
        (g.fiber.toIso.hom.hom.hom.app (op W) (gen W p))) : f = g := by
  obtain ⟨b, f⟩ := f
  obtain ⟨b', g⟩ := g
  change b = b' at hb
  subst b'
  have he : f = g := sliceQuotient_hom_ext_of_local J A B d x.base _
    (sliceQuotient_sections_local J A B d x.base a) gen
    (fun W p => eq_of_heq (h W p))
  cases he
  rfl

omit [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] in
set_option backward.isDefEq.respectTransparency false in
theorem quotientTotalSection_comp {z : (abelianQuotientStack J A B d).CoGrothendieck}
    (f : x ⟶ y) (g : y ⟶ z) (W : Over x.base) (p : x.fiber.torsor.sheaf.obj.obj (op W)) :
    HEq ((f ≫ g).fiber.toIso.hom.hom.hom.app (op W) p)
      (g.fiber.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
        (f.fiber.toIso.hom.hom.hom.app (op W) p)) := by
  let a := f.base
  let b := g.base
  let i := (QuotientObject.pullbackCompIso J A B d a b).app z.fiber
  let u := (f ≫ g).fiber.toIso.hom.hom.hom.app (op W) p
  have h : HEq (i.hom.toIso.hom.hom.hom.app (op W) u) u := by
    have h₀ : i.hom.toIso.hom.hom =
        (J.overMapPullbackComp (Type w) a b).inv.app z.fiber.torsor.sheaf :=
      QuotientObject.pullbackCompIso_hom_app_sheaf J A B d a b z.fiber
    rw [h₀, GrothendieckTopology.overMapPullbackComp_inv_app_hom_app]
    have e := (Functor.congr_obj (Over.mapComp_eq a b) W).symm
    have he : (Over.mapComp a b).inv.app W = eqToHom e := by
      apply Over.OverMorphism.ext
      rw [Over.eqToHom_left]
      rfl
    rw [he]
    have aux : ∀ {X Y : Over z.base} (e : X = Y) (q : z.fiber.torsor.sheaf.obj.obj (op Y)),
        HEq (z.fiber.torsor.sheaf.obj.map (eqToHom e).op q) q := by
      rintro X _ rfl q
      simp
    exact aux e u
  let k := (QuotientObject.pullbackFunctor J A B d a).map g.fiber
  have e := congrArg (fun m => m.toIso.hom.hom.hom.app (op W)
    (k.toIso.hom.hom.hom.app (op W) (f.fiber.toIso.hom.hom.hom.app (op W) p))) i.inv_hom_id
  exact h.symm.trans (heq_of_eq e)

end HodgeAtoms.Stack.CotangentLocal

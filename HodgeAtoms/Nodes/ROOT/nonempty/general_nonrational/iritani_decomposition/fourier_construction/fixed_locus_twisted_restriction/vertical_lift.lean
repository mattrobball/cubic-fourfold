module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "incl" => Pseudofunctor.CoGrothendieck.ι

set_option backward.isDefEq.respectTransparency false

/-- The projections of a two-Cartesian square jointly detect equality
of arrows, even when the base map is not the identity. -/
theorem bigJFixed_joint_faithful {A B C D : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom A B} {q : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B D} {s : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian p q r s) {x y : A.toSchPseudofunctor.CoGrothendieck}
    {f g : x ⟶ y} (hp : (M p).map f = (M p).map g)
    (hq : (M q).map f = (M q).map g) : f = g := by
  obtain ⟨cell, he⟩ := h.exists_lift_isEquivalence
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} r s p q cell).app
    ⟨op x.base⟩).toFunctor
  have : L.IsEquivalence := he (op x.base)
  obtain ⟨a, u⟩ := f
  obtain ⟨b, v⟩ := g
  obtain rfl : a = b := congrArg Pseudofunctor.CoGrothendieck.Hom.base hp
  have hb := B.isGroupoid x.base
  have hc := C.isGroupoid x.base
  have hu : u = v := by
    apply L.map_injective
    apply Limits.CategoricalPullback.Hom.ext
    · apply (cancel_mono ((p.naturality a.op.toLoc).hom.toNatTrans.app y.fiber)).mp
      exact (Pseudofunctor.CoGrothendieck.Hom.congr hp).trans (Category.comp_id _)
    · apply (cancel_mono ((q.naturality a.op.toLoc).hom.toNatTrans.app y.fiber)).mp
      exact (Pseudofunctor.CoGrothendieck.Hom.congr hq).trans (Category.comp_id _)
  subst v
  rfl

/-- In a product over a scheme each vertical endomorphism of the
second projection lifts uniquely with first projection the identity. -/
theorem bigJFixed_vertical_lift {A B C : StackInGroupoids.{u}} {S : Scheme.{u}}
    {p : StackInGroupoids.Hom A B} {q : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B (schemeStack S)} {s : StackInGroupoids.Hom C (schemeStack S)}
    (h : IsTwoCartesian p q r s) (x : A.toSchPseudofunctor.CoGrothendieck)
    (b : (M q).obj x ⟶ (M q).obj x) (hb : b.base = 𝟙 x.base) :
    ∃! a : x ⟶ x, a.base = 𝟙 x.base ∧ (M p).map a = 𝟙 _ ∧ (M q).map a = b := by
  obtain ⟨cell, he⟩ := h.exists_lift_isEquivalence
  obtain ⟨V, x⟩ := x
  obtain ⟨b', rfl⟩ := exists_ι_map_of_base_eq_id b hb
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} r s p q cell).app ⟨op V⟩).toFunctor
  have : L.IsEquivalence := he (op V)
  have uniq (u v : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩) (f g : u ⟶ v) : f = g :=
    Subsingleton.elim (α := u.down ⟶ v.down) f g
  let m : L.obj x ⟶ L.obj x :=
    ({ fst := 𝟙 _, snd := b', w := uniq _ _ _ _ } :
      Limits.CategoricalPullback.Hom _ _)
  obtain ⟨f, hf⟩ := L.map_surjective m
  have hp : (p.app ⟨op V⟩).toFunctor.map f = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.fst hf
  have hq : (q.app ⟨op V⟩).toFunctor.map f = b' := congrArg Limits.CategoricalPullback.Hom.snd hf
  let a := (incl A.toSchPseudofunctor V).map f
  have hpa : (M p).map a = 𝟙 _ := by
    rw [show (M p).map a = _ from Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p V f,
      hp, CategoryTheory.Functor.map_id]
    rfl
  have hqa : (M q).map a = (incl C.toSchPseudofunctor V).map b' :=
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q V f).trans
      (congrArg (incl C.toSchPseudofunctor V).map hq)
  exact ⟨a, ⟨rfl, hpa, hqa⟩, fun _ hh =>
    bigJFixed_joint_faithful h (hh.2.1.trans hpa.symm) (hh.2.2.trans hqa.symm)⟩

end HodgeAtoms

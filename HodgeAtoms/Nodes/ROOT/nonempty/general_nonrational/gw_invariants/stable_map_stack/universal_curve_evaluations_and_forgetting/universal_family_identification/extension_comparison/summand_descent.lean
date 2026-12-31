module

import Mathlib.Tactic.Choose
public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe v u w t

/-- Two disjoint presentations by the same categories, one with discrete target. -/
private theorem summandDescentFibre
    {I : Type*} {P : I → Type*} [∀ i, Category (P i)]
    {Q D : Type*} [Category Q] [Category D]
    (L : ∀ i, P i ⥤ Q) (V : ∀ i, P i ⥤ D)
    (hL : ∀ i, Nonempty (L i).FullyFaithful)
    (hV : ∀ i, Nonempty (V i).FullyFaithful)
    (sepL : ∀ i j (x : P i) (y : P j), ((L i).obj x ⟶ (L j).obj y) → i = j)
    (sepV : ∀ i j (x : P i) (y : P j), ((V i).obj x ⟶ (V j).obj y) → i = j)
    (coverL : ∀ y : Q, ∃ (i : I) (x : P i), Nonempty ((L i).obj x ≅ y))
    (coverV : ∀ y : D, ∃ (i : I) (x : P i), Nonempty ((V i).obj x ≅ y))
    (disc : ∀ {x y : D}, (x ⟶ y) → x = y)
    (thin : ∀ {x y : D} (a b : x ⟶ y), a = b) :
    ∃ E : Q ⥤ D, E.IsEquivalence ∧ ∀ i x, E.obj ((L i).obj x) = (V i).obj x := by
  classical
  choose idx rep iso using coverL
  let e (y : Q) := Classical.choice (iso y)
  let val (y : Q) := (V (idx y)).obj (rep y)
  have transfer : ∀ i j (x : P i) (y : P j),
      ((L i).obj x ⟶ (L j).obj y) → (V i).obj x = (V j).obj y := by
    intro i j x y u
    obtain rfl := sepL i j x y u
    exact disc ((V i).map ((Classical.choice (hL i)).preimage u))
  have reflect : ∀ i j (x : P i) (y : P j),
      ((V i).obj x ⟶ (V j).obj y) → Nonempty ((L i).obj x ⟶ (L j).obj y) := by
    intro i j x y u
    obtain rfl := sepV i j x y u
    exact ⟨(L i).map ((Classical.choice (hV i)).preimage u)⟩
  have unique : ∀ i j (x : P i) (y : P j)
      (a b : (L i).obj x ⟶ (L j).obj y), a = b := by
    intro i j x y a b
    obtain rfl := sepL i j x y a
    letI := (Classical.choice (hL i)).full
    letI := (Classical.choice (hV i)).faithful
    obtain ⟨a, rfl⟩ := (L i).map_surjective a
    obtain ⟨b, rfl⟩ := (L i).map_surjective b
    exact congrArg (L i).map ((V i).map_injective (thin _ _))
  let E : Q ⥤ D := {
    obj := val
    map := fun {x y} u => eqToHom
      (transfer _ _ (rep x) (rep y) ((e x).hom ≫ u ≫ (e y).inv))
    map_id := fun _ => thin _ _
    map_comp := fun _ _ => thin _ _ }
  have agree : ∀ i x, E.obj ((L i).obj x) = (V i).obj x :=
    fun i x => transfer _ i (rep _) x (e ((L i).obj x)).hom
  refine ⟨E, ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩, agree⟩
  · intro x y a b _
    apply (cancel_epi (e x).hom).1
    apply (cancel_mono (e y).inv).1
    exact unique _ _ (rep x) (rep y) _ _
  · intro x y u
    obtain ⟨a⟩ := reflect _ _ (rep x) (rep y) u
    exact ⟨(e x).inv ≫ a ≫ (e y).hom, thin _ _⟩
  · intro y
    obtain ⟨i, x, ⟨u⟩⟩ := coverV y
    exact ⟨(L i).obj x, ⟨eqToIso (agree i x) ≪≫ u⟩⟩

/-- Descend a family of fully faithful summand comparisons to a discrete target.
The lifts need only commute with pullback up to isomorphism on objects. -/
theorem summandDescent
    {C : Type*} [Category C] {S : C}
    {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v,u}}
    {Q D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t}}
    (L : ∀ (R : C) (g : R ⟶ S), P.obj ⟨op (Over.mk g)⟩ ⥤ Q.obj ⟨op R⟩)
    (V : ∀ (R : C) (g : R ⟶ S), P.obj ⟨op (Over.mk g)⟩ ⥤ D.obj ⟨op R⟩)
    (hL : ∀ R g, Nonempty (L R g).FullyFaithful)
    (hV : ∀ R g, Nonempty (V R g).FullyFaithful)
    (sepL : ∀ R g h x y, ((L R g).obj x ⟶ (L R h).obj y) → g = h)
    (sepV : ∀ R g h x y, ((V R g).obj x ⟶ (V R h).obj y) → g = h)
    (coverL : ∀ R (y : Q.obj ⟨op R⟩), ∃ g x, Nonempty ((L R g).obj x ≅ y))
    (coverV : ∀ R (y : D.obj ⟨op R⟩), ∃ g x, Nonempty ((V R g).obj x ≅ y))
    (disc : ∀ R {x y : D.obj ⟨op R⟩}, (x ⟶ y) → x = y)
    (thin : ∀ R {x y : D.obj ⟨op R⟩} (a b : x ⟶ y), a = b)
    (bcL : ∀ {T R : C} (f : T ⟶ R) (g : R ⟶ S) x,
      let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      Nonempty ((L T (f ≫ g)).obj ((P.map p.op.toLoc).toFunctor.obj x) ≅
        (Q.map f.op.toLoc).toFunctor.obj ((L R g).obj x)))
    (bcV : ∀ {T R : C} (f : T ⟶ R) (g : R ⟶ S) x,
      let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      (V T (f ≫ g)).obj ((P.map p.op.toLoc).toFunctor.obj x) =
        (D.map f.op.toLoc).toFunctor.obj ((V R g).obj x)) :
    ∃ E : Q.StrongTrans D, (∀ R, (E.app ⟨op R⟩).toFunctor.IsEquivalence) ∧
      ∀ R g x, (E.app ⟨op R⟩).toFunctor.obj ((L R g).obj x) = (V R g).obj x := by
  choose A hA agree using fun R => summandDescentFibre
    (P := fun g : R ⟶ S => ↑(P.obj ⟨op (Over.mk g)⟩))
    (L R) (V R) (hL R) (hV R) (sepL R) (sepV R) (coverL R) (coverV R) (disc R) (thin R)
  have nat : ∀ {T R : C} (f : T ⟶ R) (y : Q.obj ⟨op R⟩),
      (A T).obj ((Q.map f.op.toLoc).toFunctor.obj y) =
        (D.map f.op.toLoc).toFunctor.obj ((A R).obj y) := by
    intro T R f y
    obtain ⟨g, x, ⟨i⟩⟩ := coverL R y
    obtain ⟨j⟩ := bcL f g x
    have hy := disc R ((A R).map i.hom)
    have hj := disc T ((A T).map (j.hom ≫ (Q.map f.op.toLoc).toFunctor.map i.hom))
    exact hj.symm.trans ((agree T (f ≫ g) _).trans ((bcV f g x).trans
      (congrArg (D.map f.op.toLoc).toFunctor.obj ((agree R g x).symm.trans hy))))
  exact ⟨{
    app := fun a => Functor.toCatHom (A a.as.unop)
    naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (nat f.as.unop x)) (fun _ => thin b.as.unop _ _))
    naturality_naturality := fun {_ b _ _} _ => by ext x; exact thin b.as.unop _ _
    naturality_id := fun a => by ext x; exact thin a.as.unop _ _
    naturality_comp := fun {_ _ c} _ _ => by ext x; exact thin c.as.unop _ _
  }, hA, agree⟩

end HodgeAtoms.Stack

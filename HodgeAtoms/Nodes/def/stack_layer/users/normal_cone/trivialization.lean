module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

/-!
# Trivializations of objects of `[B/A]`

For a morphism `d : A ⟶ B` of sheaves of abelian groups on a site, an object `U` and a section
`b ∈ B(U)`, a trivialization of an object `(P, f)` of `[B/A](U)` as `τ_b` is an isomorphism of
`A_U`-torsors from the trivial torsor (TauCeti `Sheaf.Torsor.trivial`, `A_U` acting on itself by
translation) to `P` under which `f` becomes `c ↦ d c + b`.

This restates, on TauCeti's torsors, the project's old `trivialization` (there an isomorphism of
sheaves of sets `A_U ≅ P` with `e (a + c) = a • e c`, on the project's own `SheafTorsor`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- A trivialization of an object `(P, f)` of `[B/A](U)` as `τ_b`: an isomorphism of
`A_U`-torsors `e` from the trivial `A_U`-torsor to `P` with `f (e c) = d c + b` for every section
`c` of `A_U`. -/
@[blueprint "def.stack_layer.users.normal_cone.trivialization"]
structure QuotientObject.Trivialization (U : C) (x : sliceQuotientObjects J A B d U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) where
  /-- The isomorphism of torsors from the trivial torsor. -/
  iso : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) ≅ x.torsor
  /-- Under `iso`, the map to `B` is `c ↦ d c + b`. -/
  toB_eq : ∀ (W : Over U) (c : (A.over U).obj.obj (op W)),
    x.toB W (iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))) =
      ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) c +
        (B.over U).obj.map (Over.homMk W.hom (by simp)).op b

end HodgeAtoms.Stack

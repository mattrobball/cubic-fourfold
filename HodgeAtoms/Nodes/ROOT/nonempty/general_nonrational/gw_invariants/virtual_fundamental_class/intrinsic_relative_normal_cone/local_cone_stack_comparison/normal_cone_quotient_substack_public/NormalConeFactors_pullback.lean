module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# The normal-cone quotient substack `[C_{U/P}/T_{P/S}|_U]`

Over an arbitrary site, take the full subpseudofunctor of `[B/A]` on the
quotient objects whose maps to `B` admit a natural lift through `j`.
For a normal cone, the site is the slice over the base scheme and `j`
comes from the inclusion of the normal cone into the ambient cone. The
full-subpseudofunctor construction supplies its canonical strong inclusion
into `[B/A]`, while `NormalConeFactors` retains arbitrary universes for the
coefficient sheaves and the presheaf receiving the lift.
-/

@[expose] public section

universe z w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- The map `x.toB` of a quotient object over `U` admits a natural lift through
`jval` on the slice site over `U`. The family `jval` is not assumed injective
or natural; those conditions concern particular cone inclusions, not this
predicate. If `jval` is sectionwise injective, the lift is unique. -/
def NormalConeFactors {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T))
    (U : C) (x : sliceQuotientObjects J A B d U) : Prop :=
  ∃ (lift : ∀ (W : Over U), x.torsor.sheaf.obj.obj (op W) → Hval.obj (op W.left)),
    (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      jval W.left (lift W p) = x.toB W p) ∧
    (∀ {W W' : Over U} (h : W' ⟶ W) (p : x.torsor.sheaf.obj.obj (op W)),
      lift W' (x.torsor.sheaf.obj.map h.op p) =
        Hval.map h.left.op (lift W p))

/-- Restriction along `g` preserves factorization: the restricted torsor
is the pullback torsor and the restricted map `(g^*x).toB` is `x.toB`
composed with `Over.map g`, so the same lift works. -/
theorem NormalConeFactors_pullback {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T))
    {V U : C} (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U)
    (hx : NormalConeFactors J A B d Hval jval U x) :
    NormalConeFactors J A B d Hval jval V (QuotientObject.pullback J A B d g x) := by
  obtain ⟨lift, hfactor, hnatural⟩ := hx
  refine ⟨fun W p => lift ((Over.map g).obj W) p, ?_, ?_⟩
  · intro W p
    exact hfactor ((Over.map g).obj W) p
  · intro W W' h p
    exact hnatural ((Over.map g).map h) p

/-- For each fibre of `[B/A]`, the predicate that an object
`x : sliceQuotientObjects J A B d U` has a natural lift of `x.toB`
through `jval` on `Over U`. -/
@[no_expose]
noncomputable def normalConeObjectProperty {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T)) :
    (abelianQuotientStack J A B d).ObjectProperty where
  prop X := fun x => NormalConeFactors J A B d Hval jval X.as.unop x

/-- The factorization property is preserved by isomorphisms of quotient objects:
precompose a factorization with the inverse isomorphism of torsors. -/
instance {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T)) :
    (normalConeObjectProperty J A B d Hval jval).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T := ⟨by
    intro x y e hx
    change NormalConeFactors J A B d Hval jval T.as.unop x at hx
    change NormalConeFactors J A B d Hval jval T.as.unop y
    let i : y ⟶ x := e.inv
    rcases hx with ⟨lift, fac, naturality⟩
    refine ⟨fun W p => lift W (i.toIso.hom.hom.hom.app (op W) p), ?_, ?_⟩
    · intro W p
      exact (fac W _).trans (i.compatible W p)
    · intro W W' h p
      exact (congrArg (lift W')
        (NatTrans.naturality_apply i.toIso.hom.hom.hom h.op p)).trans (naturality h _)⟩

/-- Quantifying over a category `C` (objects in universe `u`, morphisms in
universe `v`), a Grothendieck topology `J` on `C`, sheaves `A` and `B` on
`(C, J)` valued in `AddCommGrpCat.{w}`, a sheaf morphism `d : A ⟶ B`, a
presheaf `Hval : Cᵒᵖ ⥤ Type z`, and a family `jval` with, for each `T : C`,
`jval T : Hval.obj (op T) → B.obj.obj (op T)`: the fibrewise predicate of
`normalConeObjectProperty J A B d Hval jval` at an object of
`LocallyDiscrete Cᵒᵖ` is `NormalConeFactors`. -/
theorem normalConeObjectProperty_prop {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T))
    (X : LocallyDiscrete Cᵒᵖ) (x : (abelianQuotientStack J A B d).obj X) :
    (normalConeObjectProperty J A B d Hval jval).prop X x =
      NormalConeFactors J A B d Hval jval X.as.unop x := by
  rfl

/-- The cone quotient substack Q(i,p): the full subpseudofunctor of
`[B/A]` of objects whose map to B factors through `j`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack"]
noncomputable def normalConeQuotientSubstack
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T)) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat :=
  letI : (normalConeObjectProperty J A B d Hval jval).IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f =>
      (normalConeObjectProperty_prop J A B d Hval jval _ _).mpr
        (NormalConeFactors_pullback J A B d Hval jval f.as.unop x
          ((normalConeObjectProperty_prop J A B d Hval jval _ _).mp hx))⟩
  (normalConeObjectProperty J A B d Hval jval).fullsubcategory


end HodgeAtoms.Stack

end

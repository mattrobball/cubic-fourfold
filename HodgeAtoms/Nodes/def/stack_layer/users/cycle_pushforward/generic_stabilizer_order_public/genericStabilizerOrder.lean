module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered

/-!
# The generic stabilizer order of an integral closed substack

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`genericStabilizerOrder` and its two existence statements (stated there over `Spec ℂ` with the
`ℂ`-points of the open substack; here the geometric points: objects over `Spec K` for every
algebraically closed field `K`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u



/-- The generic stabilizer order `e(W)` of an integral closed substack `W` of a stack over `B`
that is Deligne–Mumford, separated and of finite type over `B`: a natural number `n` such that
some dense open substack `U ⟶ W` has, at every geometric point `x` of `U` (an object over
`Spec K`, `K` algebraically closed) with image `w` in `W`, a finite automorphism group `Aut_W(w)`
of cardinality `n`. By `genericStabilizerOrder_existsUnique` exactly one such `n` exists, so `e(W)`
is that common cardinality, independent of the choice of the open. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order"]
def genericStabilizerOrder {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X) :
    ℕ :=
  Classical.epsilon fun n : ℕ =>
    ∃ (U : StackOver B) (i : StackOver.Hom U (W.W.toStackOver X))
      (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points W.W.toStack),
      dmStackOpenImmersion (W.W.toStackOver X) U i ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
        @DenseRange (dmFiniteTypeProperStacks.points W.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
          (dmFiniteTypeProperStacks.points U.X) f ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
          Finite (Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) ∧
            Nat.card (Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) = n


end HodgeAtoms.Stack.IntegralSubstack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique

/-!
# The generic stabilizer order is positive
-/

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The generic stabilizer order of an integral closed substack `W` of a stack over `B` is
positive: `W` is nonempty, so a dense open substack of it has a geometric point, whose automorphism
group is finite and contains the identity. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos"]
theorem genericStabilizerOrder_pos {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) : 0 < genericStabilizerOrder X W := by
  classical
  have hspec := Classical.epsilon_spec (genericStabilizerOrder_existsUnique X W).exists
  obtain ⟨U, i, f, _, _, hdense, hcard⟩ := hspec
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack))
  have hrange : (Set.range f).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl := hdense.closure_eq
    rw [h, closure_empty] at hcl
    exact Set.notMem_empty w₀ (hcl.symm ▸ Set.mem_univ w₀)
  obtain ⟨_, u₀, rfl⟩ := hrange
  obtain ⟨⟨S, hS, x₀⟩, _⟩ := Quot.exists_rep (show StackPoints U.X from u₀)
  obtain ⟨K₀, hK₀, ⟨eS⟩⟩ := hS
  let _ : Field K₀ := hK₀.toField
  let K := AlgebraicClosure K₀
  let φ : Spec (.of K) ⟶ S :=
    CategoryTheory.CategoryStruct.comp
      (Spec.map (CommRingCat.ofHom (R := K₀) (S := K) (algebraMap K₀ K))) eS.inv
  let x : U.X.toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of K))⟩ :=
    (U.X.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj x₀
  obtain ⟨hfin, hnat⟩ := hcard K x
  have _ : Finite (CategoryTheory.Aut ((i.left.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj x)) :=
    hfin
  have _ : Nonempty (CategoryTheory.Aut ((i.left.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj x)) :=
    ⟨1⟩
  rw [genericStabilizerOrder, ← hnat]
  exact Nat.card_pos

end HodgeAtoms.Stack.IntegralSubstack

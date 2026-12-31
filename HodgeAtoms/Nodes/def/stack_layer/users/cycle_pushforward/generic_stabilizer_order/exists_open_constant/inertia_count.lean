module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_fibre_count
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For an integral closed substack `W` and an object `y` of `W` over a scheme `T`, there is a
function `d : T → ℕ` such that the pullback of `y` to every geometric point `g : Spec K ⟶ T` has a
finite automorphism group with `d` (of the image point of `g`) elements, and every sublevel set
`{s | d s ≤ n}` is open and retrocompact in `T`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_count"]
theorem exists_inertia_count {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)
    (T : Scheme.{u}) (y : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ d : T → ℕ,
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
        Finite (Aut ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ∧
          Nat.card (Aut ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) =
            d (g default)) ∧
      ∀ n : ℕ, IsOpen {s : T | d s ≤ n} ∧ IsRetrocompact {s : T | d s ≤ n} := by
  -- the inertia of `y` is a finite unramified scheme over `T`
  obtain ⟨I, p, hfin, hunr, hlfp, he⟩ := exists_inertia_scheme X W T y
  -- whose geometric fibre count has the required properties
  obtain ⟨d, hd₁, hd₂⟩ := exists_geometricFibreCount p
  refine ⟨d, fun K _ _ g => ?_, hd₂⟩
  obtain ⟨e⟩ := he K g
  obtain ⟨hf, hc⟩ := hd₁ K g
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hc⟩

end HodgeAtoms.Stack.IntegralSubstack

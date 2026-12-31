module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.open_constructible_retrocompact

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For the geometric fibre count `d` of a finite, formally unramified morphism `p : I ⟶ T`
locally of finite presentation, every sublevel set `{s | d s ≤ n}` is retrocompact: it is open
and constructible, being the complement of the superlevel set `{s | n + 1 ≤ d s}` (closed, and
constructible, by `fibre_count_ge_closed` and `fibre_count_ge_constructible`). -/
@[blueprint "sublevel_retrocompact"]
theorem sublevel_retrocompact {I T : Scheme.{u}} (p : I ⟶ T) [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) :
    ∀ n : ℕ, IsRetrocompact {s : T | d s ≤ n} := by
  intro n
  have heq : {s : T | d s ≤ n} = {s : T | n + 1 ≤ d s}ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    omega
  rw [heq]
  have hge := fibre_count_ge_closed p d hd (n + 1)
  exact open_constructible_retrocompact hge.isOpen_compl
    (fibre_count_ge_constructible p d hd (n + 1)).compl

end HodgeAtoms.Stack.IntegralSubstack

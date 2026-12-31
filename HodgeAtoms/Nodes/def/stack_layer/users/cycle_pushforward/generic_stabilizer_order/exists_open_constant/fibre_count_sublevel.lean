module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.sublevel_retrocompact

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For the geometric fibre count `d` of a finite, formally unramified morphism `p : I ⟶ T`
locally of finite presentation, every sublevel set `{s | d s ≤ n}` is open and retrocompact:
etale-locally on `T` the morphism is a finite disjoint union of copies of `T` (Tag 04HJ), so the
count is locally constant and the sublevel sets are open constructible, hence retrocompact. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_sublevel"]
theorem fibre_count_sublevel {I T : Scheme.{u}} (p : I ⟶ T) [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) :
    ∀ n : ℕ, IsOpen {s : T | d s ≤ n} ∧ IsRetrocompact {s : T | d s ≤ n} := by
  intro n
  have hge : IsClosed {s : T | n + 1 ≤ d s} := fibre_count_ge_closed p d hd (n + 1)
  have hretro : IsRetrocompact {s : T | d s ≤ n} := sublevel_retrocompact p d hd n
  have heq : {s : T | d s ≤ n} = {s : T | n + 1 ≤ d s}ᶜ := by
    ext s
    show (d s ≤ n) ↔ ¬ (n + 1 ≤ d s)
    omega
  exact ⟨heq ▸ hge.isOpen_compl, hretro⟩

end HodgeAtoms.Stack.IntegralSubstack

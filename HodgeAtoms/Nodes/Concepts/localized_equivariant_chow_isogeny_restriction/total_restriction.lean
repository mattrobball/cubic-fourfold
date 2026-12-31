module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- A direct sum of bijective additive maps composed with the summand inclusions is bijective. -/
theorem directSum_toAddMonoid_of_comp_bijective {I : Type*} [DecidableEq I] {M N : I →
    Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] (g : ∀ i, M i →+ N i)
    (hg : ∀ i, Function.Bijective (g i)) :
    Function.Bijective (DirectSum.toAddMonoid fun i => (DirectSum.of N i).comp (g i)) := by
  have h : (DirectSum.toAddMonoid fun i => (DirectSum.of N i).comp (g i)) = DirectSum.map g := by
    apply DirectSum.addHom_ext
    intro i y
    rw [DirectSum.toAddMonoid_of, DirectSum.map_of, AddMonoidHom.comp_apply]
  rw [h]
  exact ⟨(DirectSum.map_injective g).2 fun i => (hg i).1,
    (DirectSum.map_surjective g).2 fun i => (hg i).2⟩


end HodgeAtoms.Stack

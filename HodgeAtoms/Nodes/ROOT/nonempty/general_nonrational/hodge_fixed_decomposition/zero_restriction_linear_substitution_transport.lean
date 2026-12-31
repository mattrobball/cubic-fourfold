module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem

public section

open CategoryTheory

namespace HodgeAtoms

/-- A continuous algebra hom `E` that kills the identified bulk coordinates is unchanged by
precomposition with `σ` when `σ` is continuous, acts linearly on those coordinates, and fixes
the joint kernel of the bulk derivatives. The identification of the domain algebras is
eliminated while both are variables. -/
@[blueprint "zero_restriction_linear_substitution_transport"]
theorem zeroRestriction_linearSubstitution_transport
    {A D : AlgCat.{0} ℂ} (h : A = D)
    {τA : TopologicalSpace A} {τD : TopologicalSpace D} (hτ : HEq τA τD)
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    {g : {k : ℕ // 0 < k} → D} (hbg : HEq b g)
    (ops : @LaurentConeBulkOperators A _ _ τA _ _ d z a Q b)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (hj : Function.Injective j)
    (σ : A →ₐ[ℂ] A)
    (hσcont : @Continuous A A τA τA σ)
    (hσfix : ∀ y : A, (∀ k, ops.bulkDerivative k y = 0) → σ y = y)
    (hσb : ∀ k, σ (b k) = bulkLinearSubstitution b j M k)
    {B : Type} [Ring B] [Algebra ℂ B] [TopologicalSpace B] [T2Space B]
    (E : D →ₐ[ℂ] B) (hE : @Continuous D B τD _ E)
    (hkill : ∀ k, E (g k) = 0) (x : A) :
    E ((eqToIso h).toAlgEquiv (σ x)) = E ((eqToIso h).toAlgEquiv x) := by
  cases h
  cases eq_of_heq hτ
  cases eq_of_heq hbg
  have hid : ∀ y : A, (eqToIso (rfl : (A : AlgCat.{0} ℂ) = A)).toAlgEquiv y = y :=
    fun _ => rfl
  rw [hid (σ x), hid x]
  apply zeroRestrictionGeneratorCriterion E σ hE hσcont
    (bulkFreeCoordinatesDense ops).2.2.2 (fun y hy => hσfix y hy.1) hkill
  intro k
  rw [hσb k]
  classical
  by_cases hk : ∃ γ, j γ = k
  · rcases hk with ⟨γ, rfl⟩
    rw [bulkLinearSubstitution_apply_of_mem b j M hj γ]
    refine Submodule.sum_mem _ (fun β _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j β, rfl⟩)
  · rw [bulkLinearSubstitution_apply_of_not_mem b j M k hk]
    exact Submodule.subset_span ⟨k, rfl⟩

end HodgeAtoms

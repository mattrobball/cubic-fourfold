module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.chern_operation_total_nilpotent

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- On a separated finite-type Deligne–Mumford stack over a field, the rational Chow
groups vanish in all degrees above a uniform natural-number bound. -/
theorem exists_dim_bound_rationalChowGroup_subsingleton
    {K : Type u} [Field K] (F : StackOver (Spec (CommRingCat.of K)))
    (hF : IsSeparatedDMFiniteType F) :
    ∃ D : ℕ, ∀ k : ℤ, (D : ℤ) < k → Subsingleton (rationalChowGroup F.X k) := by
  obtain ⟨D, hD⟩ := exists_integralClosedSubstack_dimension_le F hF
  refine ⟨D, fun k hk => ?_⟩
  apply rationalChowGroup_subsingleton_of_forall_dimension_ne hF k
  intro T hT h0
  have hle := hD T
  have h1 : Int.toNat k ≤ D := by
    exact_mod_cast (hT ▸ hle)
  have hkD : k ≤ (D : ℤ) := by
    have h2 : ((k.toNat : ℤ) ≤ (D : ℤ)) := by exact_mod_cast h1
    rwa [Int.toNat_of_nonneg h0] at h2
  omega

end HodgeAtoms.Stack

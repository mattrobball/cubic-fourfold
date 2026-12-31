module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

namespace HodgeAtoms.Stack

/-- Intertwining representations of the operational ring can be tested on homogeneous classes. -/
public theorem equivariantOperationalChowRing_intertwine
    {k : Type*} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
    {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (φ₁ : equivariantOperationalChowRing X →ₐ[ℚ] Module.End ℚ M)
    (φ₂ : equivariantOperationalChowRing X →ₐ[ℚ] Module.End ℚ N)
    (R : M →ₗ[ℚ] N)
    (hgen : ∀ (a : equivariantOperationalChowRing X) (p : ℤ),
      a.val ∈ EquivariantOperationalChowClass X p → ∀ u, φ₂ a (R u) = R (φ₁ a u))
    (c : equivariantOperationalChowRing X) (u : M) :
    φ₂ c (R u) = R (φ₁ c u) := by
  refine Algebra.adjoin_induction (R := ℚ)
    (s := ⋃ p : ℤ, (EquivariantOperationalChowClass X p : Set (EquivariantChowOperators X)))
    (p := fun a ha => ∀ x, φ₂ ⟨a, ha⟩ (R x) = R (φ₁ ⟨a, ha⟩ x))
    ?_ ?_ ?_ ?_ c.property u
  · intro a ha
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ha
    exact hgen ⟨a, Algebra.subset_adjoin ha⟩ p hp
  · intro q x
    change φ₂ (algebraMap ℚ (equivariantOperationalChowRing X) q) (R x) = R (φ₁ (algebraMap ℚ (equivariantOperationalChowRing X) q) x)
    rw [φ₂.commutes, φ₁.commutes]
    exact (R.map_smul q x).symm
  · intro a b ha hb ih jh x
    change φ₂ (⟨a, ha⟩ + ⟨b, hb⟩) (R x) = R (φ₁ (⟨a, ha⟩ + ⟨b, hb⟩) x)
    rw [map_add φ₂, map_add φ₁, LinearMap.add_apply, LinearMap.add_apply,
      ih x, jh x, map_add R]
  · intro a b ha hb ih jh x
    change φ₂ (⟨a, ha⟩ * ⟨b, hb⟩) (R x) = R (φ₁ (⟨a, ha⟩ * ⟨b, hb⟩) x)
    rw [map_mul φ₂, map_mul φ₁, mul_apply_eq_comp, mul_apply_eq_comp, jh x, ih]

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace HodgeAtoms

/-- Let `deg : G → ℤ` be an additive map whose kernel is `K`, and let `S` be a submonoid of `G/K`
on which `deg` is nonnegative and which contains a class of degree one. Then `deg` induces an
additive isomorphism from `S` to the natural numbers. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.degree_monoid_equiv"]
theorem exists_addEquiv_nat_of_degree {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    (deg : G →+ ℤ) (hK : ∀ z, z ∈ K ↔ deg z = 0) (S : AddSubmonoid (G ⧸ K))
    (hnn : ∀ z : G, (QuotientAddGroup.mk z : G ⧸ K) ∈ S → 0 ≤ deg z)
    (z₀ : G) (hz₀ : (QuotientAddGroup.mk z₀ : G ⧸ K) ∈ S) (h1 : deg z₀ = 1) :
    ∃ e : S ≃+ ℕ, ∀ (z : G) (hz : (QuotientAddGroup.mk z : G ⧸ K) ∈ S),
      ((e ⟨QuotientAddGroup.mk z, hz⟩ : ℕ) : ℤ) = deg z := by
  let D : G ⧸ K →+ ℤ := QuotientAddGroup.lift K deg (fun z hz => (hK z).1 hz)
  have hDmk : ∀ z : G, D (QuotientAddGroup.mk z) = deg z := fun _ => rfl
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 ?_
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H z => exact (QuotientAddGroup.eq_zero_iff z).2 ((hK z).2 hq)
  have hS : ∀ s : S, 0 ≤ D s := by
    rintro ⟨q, hq⟩
    induction q using QuotientAddGroup.induction_on with
    | H z => exact hnn z hq
  let φ : S →+ ℕ :=
    { toFun := fun s => (D s).toNat
      map_zero' := by simp
      map_add' := fun a b => by
        simpa using Int.toNat_add (hS a) (hS b) }
  have hφ : ∀ s : S, ((φ s : ℕ) : ℤ) = D s := fun s => Int.toNat_of_nonneg (hS s)
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hDinj
      rw [← hφ a, ← hφ b, hab]
    · intro n
      refine ⟨n • ⟨QuotientAddGroup.mk z₀, hz₀⟩, ?_⟩
      have : ((φ (n • ⟨QuotientAddGroup.mk z₀, hz₀⟩) : ℕ) : ℤ) = n := by
        rw [hφ]
        simp [hDmk, h1]
      exact_mod_cast this
  refine ⟨AddEquiv.ofBijective φ hbij, fun z hz => ?_⟩
  exact hφ ⟨QuotientAddGroup.mk z, hz⟩

end HodgeAtoms

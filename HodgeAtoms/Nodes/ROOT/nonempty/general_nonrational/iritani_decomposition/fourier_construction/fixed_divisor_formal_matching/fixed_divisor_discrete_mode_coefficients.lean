module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_modes

@[expose] public section

namespace HodgeAtoms

/-- The nonnegative Taylor modes and the single residue in each negative degree. -/
@[blueprint "fixed_divisor_discrete_mode_coefficients"]
theorem fixedDivisorDiscreteModeCoefficients {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : Rˣ) (p : Polynomial R) (a : ℕ+ →₀ R) :
    let modes := fixedDivisorDiscreteModes z p a
    (∀ n : ℕ, modes.coeff (n : ℤ) =
      (p.eval ((n : R) * z) +
        a.sum (fun k b => b * (↑(z⁻¹) : R) * algebraMap ℚ R ((n : ℚ) + k.val)⁻¹)) *
      (↑(z⁻¹) : R) ^ n * algebraMap ℚ R (n.factorial : ℚ)⁻¹) ∧
    ∀ k : ℕ+, modes.coeff (-(k.val : ℤ)) =
      a k * ((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1) := by
  classical
  constructor
  · intro n
    have apart (k : ℕ+) : (n : ℤ) ≠ -(k.val : ℤ) := by
      have hk : 0 < (k.val : ℤ) := by exact_mod_cast k.property
      omega
    simp [fixedDivisorDiscreteModes, Finsupp.sum, apart,
      HahnSeries.ofPowerSeries_apply_coeff]
  · intro k
    have regular (F : PowerSeries R) :
        (HahnSeries.ofPowerSeries ℤ R F).coeff (-(k.val : ℤ)) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨n, hn⟩
      change (n : ℤ) = -(k.val : ℤ) at hn
      have hk : 0 < (k.val : ℤ) := by exact_mod_cast k.property
      omega
    have eqPole (l : ℕ+) : (-(k.val : ℤ) = -(l.val : ℤ)) ↔ k = l := by
      simp [PNat.coe_inj]
    by_cases hk : a k = 0 <;>
      simp [fixedDivisorDiscreteModes, Finsupp.sum, regular, HahnSeries.coeff_single,
        eqPole, Finset.sum_ite_eq, Finsupp.mem_support_iff, hk]

end HodgeAtoms

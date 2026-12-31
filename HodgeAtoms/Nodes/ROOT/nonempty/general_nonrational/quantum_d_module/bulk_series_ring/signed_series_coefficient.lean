module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data

@[expose] public section

namespace HodgeAtoms

/-- The coefficient at an admissible bulk profile in the given homogeneous component. -/
@[blueprint "signed_series_coefficient"]
noncomputable def signedSeriesCoefficient
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (shift : J → ℤ) (parity : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (shift j : ZMod 2) = parity j)
    (f : (signedSeriesRingData pieces shift parity hEven hParity).1)
    (v : ℤ) (I : {I : J →₀ ℕ // ∀ j, parity j = 1 → I j ≤ 1}) : R := by
  let familyData := signedCoefficientFamily pieces shift parity hEven hParity
  let family := familyData.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := by
    dsimp only [family, familyData, signedCoefficientFamily]
    infer_instance
  change DirectSum ℤ family at f
  exact (f v I).1

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

/-- Let `B` be the Novikov series ring of a monoid `M` with energy positive away from zero over a
field `K`, and let `τ_1, …, τ_b ∈ B[[t̃_1, …, t̃_n]]`. For indices `j_1, …, j_b`, let `L` be the
`b × b` matrix over `B` of linear coefficients `∂τ_a/∂t̃_{j}|_{t̃ = 0}` and `J⁰` its image over `K`
under the constant-coefficient map `q₀`. If `det J⁰ ≠ 0`, then `det L` is a unit of `B`, and
`q₀(det L) = det J⁰`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit"]
theorem minor_determinant_isUnit {M K : Type*} [AddCommMonoid M] [Field K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    {n b : ℕ} (τ : Fin b → MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy))
    (J : Fin b → Fin n) :
    let L : Matrix (Fin b) (Fin b) (TauCeti.NovikovSeries K M energy) :=
      Matrix.of fun a j => MvPowerSeries.coeff (Finsupp.single (J j) 1) (τ a)
    let J₀ : Matrix (Fin b) (Fin b) K := Matrix.of fun a j => (L a j).coeff 0
    J₀.det ≠ 0 → IsUnit L.det ∧ L.det.coeff 0 = J₀.det := by
  intro L J₀ hdet
  classical
  obtain ⟨q, hq⟩ := ESeries.exponentZeroRingHom (K := K) energy positive
  have hconst : L.det.coeff 0 = J₀.det := by
    rw [← hq, RingHom.map_det]
    congr 1
    ext a j
    simp [J₀, hq]
  refine ⟨?_, hconst⟩
  obtain ⟨-, ε, -, -, -, y, S, -, -, hinv⟩ :=
    novikov_geometric_inverse energy positive L.det (Units.mk0 J₀.det hdet) hconst
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at hinv
  rw [sub_sub_cancel] at hinv
  exact isUnit_iff_exists_inv.mpr ⟨TauCeti.NovikovSeries.single 0 J₀.det⁻¹ * y, by
    rw [← mul_assoc, mul_comm L.det (TauCeti.NovikovSeries.single 0 J₀.det⁻¹), hinv]⟩

end HodgeAtoms

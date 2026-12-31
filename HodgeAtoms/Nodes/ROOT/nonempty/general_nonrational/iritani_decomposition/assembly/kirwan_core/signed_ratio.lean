module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_entry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_substitution
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Ring.Parity

public section

namespace HodgeAtoms

open TauCeti

local notation "Loop(" p "," e "," D ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p
    (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
      (LaurentSeries (LaurentPolynomial ℂ)))) D e

/-- After an endomorphism of the loop-series ring, the ratio
`Φ * A⁻¹` recovers the signed action matrix coefficientwise with the reverse
Koszul sign. -/
theorem kirwanSignedRatio_coeff
    {R : Type*} {D K : Type} [Ring R] [Fintype K] [DecidableEq K]
    [LinearOrder K] [AddCommMonoid D]
    (𝒜 : ZMod 2 → AddSubgroup R)
    (hcomm : ∀ (s t : ZMod 2) (x y : R), x ∈ 𝒜 s → y ∈ 𝒜 t →
      y * x = (-1) ^ (s.val * t.val) * (x * y))
    (p : K → ZMod 2) (e : D →+ ℝ)
    (u φ E : K → K → R)
    (hu : ∀ a j, u a j ∈ 𝒜 (p a + p j))
    (hE : ∀ i j, E i j ∈ 𝒜 (p i + p j))
    (Ψ : (K → R) ≃ₗ[R] (K → R))
    (hact : ∀ j, Ψ (u j) = φ j)
    (hcol : ∀ i j, E i j = Ψ (Pi.basisFun R K j) i)
    (f : Loop(p, e, D) →+* Loop(p, e, D))
    (ρ : R →+* Loop(p, e, D))
    (A Φ : Matrix K K Loop(p, e, D)) (hA : IsUnit A)
    (h₁ : ∀ i a, f (A i a) = (-1) ^ ((p a + p i).val * (p i).val) * ρ (u a i))
    (h₂ : ∀ i a, f (Φ i a) = (-1) ^ ((p a + p i).val * (p i).val) * ρ (φ a i))
    (hpar : ∀ i j d n k z,
      ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z ≠ 0 →
        (TauCeti.oddDegree p n : ZMod 2) = p i + p j)
    (i j : K) :
    ∀ d n k z,
      ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z =
        (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
          ((((f ((Φ * Ring.inverse A) i j)).coeff d).coeff n).coeff k).coeff z := by
  have hsum : ∀ a i, ∑ j, u a j * E i j = φ a i := by
    intro a i
    have hrepr : u a = ∑ j, u a j • Pi.basisFun R K j := by
      funext t
      rw [Finset.sum_apply]
      simp [Pi.basisFun_apply, Pi.smul_apply, Pi.single_apply]
    have hψ : Ψ (u a) = ∑ j, u a j • Ψ (Pi.basisFun R K j) := by
      conv_lhs => rw [hrepr]
      simp only [map_sum, map_smul]
    calc ∑ j, u a j * E i j
        = ∑ j, u a j * (Ψ (Pi.basisFun R K j) i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcol i j]
      _ = (∑ j, u a j • Ψ (Pi.basisFun R K j)) i := by
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.smul_apply, smul_eq_mul]
      _ = (Ψ (u a)) i := by rw [hψ]
      _ = φ a i := congrFun (hact a) i
  have hcancel := signedComparison_cancel 𝒜 hcomm p u φ E hu hE hsum
    f ρ A Φ hA h₁ h₂ i j
  have hcancel' : f ((Φ * Ring.inverse A) i j) =
      (-1) ^ ((p i + p j).val * (((p i).val : ZMod 2).val)) * ρ (E i j) := by
    rw [ZMod.natCast_zmod_val]
    exact hcancel
  have hcoeff := (signedLoopEntry_iff p e (p i + p j) (p i).val
    (ρ (E i j)) (f ((Φ * Ring.inverse A) i j)) (hpar i j)).mp hcancel'
  intro d n k z
  have h1 := hcoeff d n k z
  have hsign : ((-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val)) *
      ((-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val)) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨TauCeti.oddDegree p n * (p i).val, rfl⟩
  calc ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z
      = (1 : ℂ) * ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z := by
          rw [one_mul]
    _ = (((-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val)) *
          ((-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val))) *
          ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z := by
          rw [hsign]
    _ = (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
          ((-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
            ((((ρ (E i j)).coeff d).coeff n).coeff k).coeff z) := by
          rw [mul_assoc]
    _ = (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
          ((((f ((Φ * Ring.inverse A) i j)).coeff d).coeff n).coeff k).coeff z := by
          rw [← h1]

end HodgeAtoms

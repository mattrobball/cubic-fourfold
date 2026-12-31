module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent

import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import Mathlib.Data.Finset.Fold
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- A fixed matrix product coefficient only uses a finite interval of Laurent indices
for each curve split and bulk split. -/
theorem mulVec_coeff_zero_of_window {K Wdeg : Type} [Fintype K] [LinearOrder K]
    [AddCommMonoid Wdeg] (p : K → ZMod 2) (eW : Wdeg →+ ℝ)
    (Ψraw : Matrix K K 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ)))
    (v : K → 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ)))
    (i0 : K) (d0 : Wdeg) (m0 : K →₀ ℕ) (k0 z0 : ℤ)
    (Ad0 : Finset (Wdeg × Wdeg)) (hAd0 : ∀ q, q ∈ Ad0 ↔ q.1 + q.2 = d0)
    (loΨ : K → Wdeg → (K →₀ ℕ) → ℤ)
    (hloΨ_spec : ∀ j d m k, k < loΨ j d m → (((Ψraw i0 j).coeff d).coeff m).coeff k = 0)
    (lo : Wdeg → (K →₀ ℕ) → ℤ)
    (hzero : ∀ j (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), Finsupp.degree m ≤ Finsupp.degree m0 →
      (k < lo d m ∨ (d,k) ∈ ((Finset.univ : Finset K).biUnion fun t =>
        Ad0.biUnion fun pd => (Finset.HasAntidiagonal.antidiagonal m0).biUnion fun pm =>
          (Finset.Icc (lo pd.2 pm.2) (k0 - loΨ t pd.1 pm.1)).image fun a => (pd.2,a))) →
      (((v j).coeff d).coeff m).coeff k = 0) :
    ((((Ψraw.mulVec v i0).coeff d0).coeff m0).coeff k0).coeff z0 = 0 := by
  by_cases hm0 : OddSquarefree p m0
  · simp only [Matrix.mulVec, dotProduct, NovikovSeries.coeff_sum, superCoeff_sum,
      HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [novikovSuper_coeff_mul (Ψraw i0 j) (v j) d0 Ad0 hAd0 hm0,
      HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun pd hpd => ?_
    rw [HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun pm hpm => ?_
    have hpm_le : Finsupp.degree pm.2 ≤ Finsupp.degree m0 := by
      have h1 := congrArg (Finsupp.degree : (K →₀ ℕ) →+ ℕ) (Finset.HasAntidiagonal.mem_antidiagonal.mp hpm)
      rw [map_add] at h1; omega
    have hprod0 : (((((Ψraw i0 j).coeff pd.1).coeff pm.1 *
        ((v j).coeff pd.2).coeff pm.2).coeff k0).coeff z0) = 0 := by
      rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun pk hpk => ?_
      have hpk_add : pk.1 + pk.2 = k0 := (Finset.mem_antidiagonal.mp hpk).2.2
      by_cases hk1 : pk.1 < loΨ j pd.1 pm.1
      · rw [hloΨ_spec j pd.1 pm.1 pk.1 hk1, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · have ha0 := hzero j pd.2 pm.2 pk.2 hpm_le (by
          by_cases hk2 : pk.2 < lo pd.2 pm.2
          · exact Or.inl hk2
          right
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_biUnion.mpr ⟨pd, hpd,
              Finset.mem_biUnion.mpr ⟨pm, hpm,
                Finset.mem_image.mpr ⟨pk.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩⟩⟩)
        rw [ha0, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) with hu | hu
    · rw [hu, one_smul, hprod0]
    · rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, hprod0, neg_zero]
  · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm0,
      HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end HodgeAtoms

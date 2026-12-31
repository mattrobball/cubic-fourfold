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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_slice_restriction_mul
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

/-- Apply a `ℂ`-linear functional coefficientwise to a polynomial with coefficients in a `ℂ`-module. -/
def polyMapLinear {M : Type} [Semiring M] [Module ℂ M]
    (ψ : M →ₗ[ℂ] ℂ) (P : Polynomial M) : Polynomial ℂ :=
  ∑ n ∈ P.support, Polynomial.monomial n (ψ (P.coeff n))

theorem polyMapLinear_zero {M : Type} [Semiring M] [Module ℂ M]
    (ψ : M →ₗ[ℂ] ℂ) : polyMapLinear ψ 0 = 0 := by
  simp [polyMapLinear]

theorem polyMapLinear_coeff {M : Type} [Semiring M] [Module ℂ M]
    (ψ : M →ₗ[ℂ] ℂ) (P : Polynomial M) (n : ℕ) :
    (polyMapLinear ψ P).coeff n = ψ (P.coeff n) := by
  dsimp only [polyMapLinear]
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single_of_mem n hn (fun k _ hkn => by rw [Polynomial.coeff_monomial_of_ne _ hkn.symm]),
      Polynomial.coeff_monomial_same]
  · rw [Finset.sum_eq_zero (fun k hk => by
      rw [Polynomial.coeff_monomial_of_ne _ (fun h => hn (by rw [h]; exact hk))]),
      Polynomial.notMem_support_iff.mp hn, map_zero]

theorem polyMapLinear_sum {M : Type} [Semiring M] [Module ℂ M]
    {α : Type} (s : Finset α) (ψ : M →ₗ[ℂ] ℂ) (f : α → Polynomial M) :
    polyMapLinear ψ (∑ i ∈ s, f i) = ∑ i ∈ s, polyMapLinear ψ (f i) := by
  refine Polynomial.ext fun n => ?_
  rw [polyMapLinear_coeff, Polynomial.finsetSum_coeff, map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => (polyMapLinear_coeff ψ (f i) n).symm

/-- Package a polynomial coefficient family `(d, m, k) ↦ P : Polynomial ℂ` that vanishes off
odd-squarefree monomials and is bounded below in `k` at each `(d, m)` as an element of the
Novikov super Laurent-series ring `RW`. -/
def rwOfPolyFamily {K Wdeg : Type} [LinearOrder K] [AddCommMonoid Wdeg]
    (p : K → ZMod 2) (eW : Wdeg →+ ℝ)
    (heW_fin : ∀ C : ℝ, {d : Wdeg | eW d < C}.Finite)
    (f : Wdeg → (K →₀ ℕ) → ℤ → Polynomial ℂ)
    (hsq : ∀ d m k, ¬ OddSquarefree p m → f d m k = 0)
    (hbdd : ∀ d m, ∃ lo : ℤ, ∀ k < lo, f d m k = 0) :
    TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
      Wdeg eW :=
  { coeff := fun d =>
      { coeff := fun m =>
          { coeff := fun k => (f d m k).toLaurent
            isPWO_support' := by
              obtain ⟨lo, hlo⟩ := hbdd d m
              refine (Set.IsWF.isPWO (BddBelow.isWF ⟨lo, fun k hk => ?_⟩))
              by_contra hlt
              rw [not_le] at hlt
              exact hk (by dsimp only; rw [hlo k hlt, map_zero]) }
        coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
          refine HahnSeries.ext (funext fun k => ?_)
          change (f d m k).toLaurent = 0
          rw [hsq d m k hm, map_zero] }
    finite_lt := fun C => (heW_fin C).subset fun _ h => h.2 }

/-- The `(d, m, k, z)` coefficient of `rwOfPolyFamily`. -/
theorem rwOfPolyFamily_coeff {K Wdeg : Type} [LinearOrder K] [AddCommMonoid Wdeg]
    (p : K → ZMod 2) (eW : Wdeg →+ ℝ)
    (heW_fin : ∀ C : ℝ, {d : Wdeg | eW d < C}.Finite)
    (f : Wdeg → (K →₀ ℕ) → ℤ → Polynomial ℂ)
    (hsq : ∀ d m k, ¬ OddSquarefree p m → f d m k = 0)
    (hbdd : ∀ d m, ∃ lo : ℤ, ∀ k < lo, f d m k = 0)
    (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ) :
    ((((rwOfPolyFamily p eW heW_fin f hsq hbdd).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then (f d m k).coeff z.toNat else 0 := by
  change ((f d m k).toLaurent).coeff z = if 0 ≤ z then (f d m k).coeff z.toNat else 0
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    conv_lhs => rw [← hzn]
    exact LaurentPolynomial.coeff_toLaurent_natCast (f d m k) z.toNat
  · rw [ite_eq_right hz]
    by_contra hne
    have hmem : z ∈ (f d m k).toLaurent.coeff.support := Finsupp.mem_support_iff.mpr hne
    rw [LaurentPolynomial.support_coeff_toLaurent] at hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_map.mp hmem
    exact hz (hn ▸ Int.natCast_nonneg n)

/-- Algebraic `sgn`-flip lemma: if a matrix `M` over `RW` satisfies the degree-parity condition
`(oddDegree p m + degNat i) % 2 = degNat j % 2` on its support, then right matrix-vector
multiplication `M.mulVec c_RW` matches left super-convolution with the `sgn` factors. -/
theorem rw_mulVec_of_chamberAction_parity
    {K Wdeg : Type} [Fintype K] [LinearOrder K] [AddCommMonoid Wdeg]
    (p : K → ZMod 2) (degNat : K → ℕ) (eW : Wdeg →+ ℝ)
    (heW_pos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d)
    (heW_fin : ∀ C : ℝ, {d : Wdeg | eW d < C}.Finite)
    (M : Matrix K K (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
      Wdeg eW))
    (c_RW f_RW : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
      Wdeg eW)
    (hM_par : ∀ i j d m, ((M i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2)
    (hconv : ∀ i d m, OddSquarefree p m →
      let sgn (n : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p n * q)
      ((f_RW i).coeff d).coeff m =
        ∑ j, ∑ pd ∈ (finite_add_eq_of_energy heW_pos heW_fin d).toFinset,
          ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
            (sgn m (degNat i) * sgn pm.1 (degNat j) * sgn pm.2 (degNat i)) •
              (((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) •
                (((c_RW j).coeff pd.1).coeff pm.1 * ((M i j).coeff pd.2).coeff pm.2))) :
    f_RW = M.mulVec c_RW := by
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let sgn (n : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p n * q)
  funext i
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
  by_cases hm : OddSquarefree p m
  · let Ad := (finite_add_eq_of_energy heW_pos heW_fin d).toFinset
    have hAd : ∀ q : Wdeg × Wdeg, q ∈ Ad ↔ q.1 + q.2 = d := fun q => Set.Finite.mem_toFinset _
    rw [hconv i d m hm]
    simp only [Matrix.mulVec, dotProduct, NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [novikovSuper_coeff_mul (M i j) (c_RW j) d Ad hAd hm]
    -- Swap `(pd.1, pd.2)` and `(pm.1, pm.2)` on RHS.
    have hswap_Ad : ∑ pd ∈ Ad, ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) •
            (((M i j).coeff pd.1).coeff pm.1 * ((c_RW j).coeff pd.2).coeff pm.2) =
        ∑ pd ∈ Ad, ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.2 pm.1) •
            (((M i j).coeff pd.2).coeff pm.2 * ((c_RW j).coeff pd.1).coeff pm.1) := by
      refine (Finset.sum_equiv (Equiv.prodComm Wdeg Wdeg)
        (fun x => by simp [hAd, add_comm])
        (fun pd _ => ?_)).symm
      exact (Finset.sum_equiv (Equiv.prodComm (K →₀ ℕ) (K →₀ ℕ))
        (fun y => by simp [Finset.HasAntidiagonal.mem_antidiagonal, add_comm])
        (fun pm _ => rfl)).symm
    rw [hswap_Ad]
    refine Finset.sum_congr rfl fun pd _ => Finset.sum_congr rfl fun pm hpm => ?_
    by_cases hM0 : ((M i j).coeff pd.2).coeff pm.2 = 0
    · simp [hM0]
    · have hpar := hM_par i j pd.2 pm.2 hM0
      have hpm_add : pm.1 + pm.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hpm
      have hodd_m : TauCeti.oddDegree p m = TauCeti.oddDegree p pm.1 + TauCeti.oddDegree p pm.2 := by
        rw [← hpm_add, map_add]
      have hswap_k : TauCeti.koszulExponent p pm.1 pm.2 + TauCeti.koszulExponent p pm.2 pm.1 =
          TauCeti.oddDegree p pm.1 * TauCeti.oddDegree p pm.2 :=
        koszulExponent_add_swap p (hpm_add.symm ▸ hm)
      have hpar_exp :
          (TauCeti.oddDegree p m * degNat i + TauCeti.oddDegree p pm.1 * degNat j +
            TauCeti.oddDegree p pm.2 * degNat i + TauCeti.koszulExponent p pm.1 pm.2) % 2 =
          TauCeti.koszulExponent p pm.2 pm.1 % 2 := by
        have h1 : (TauCeti.oddDegree p pm.1 * degNat j) % 2 =
            (TauCeti.oddDegree p pm.1 * (TauCeti.oddDegree p pm.2 + degNat i)) % 2 := by
          rw [Nat.mul_mod, ← hpar, ← Nat.mul_mod]
        have h2 : (TauCeti.oddDegree p pm.1 * (TauCeti.oddDegree p pm.2 + degNat i)) =
            TauCeti.oddDegree p pm.1 * TauCeti.oddDegree p pm.2 +
              TauCeti.oddDegree p pm.1 * degNat i := Nat.mul_add _ _ _
        have h3 : TauCeti.oddDegree p m * degNat i =
            TauCeti.oddDegree p pm.1 * degNat i + TauCeti.oddDegree p pm.2 * degNat i := by
          rw [hodd_m, Nat.add_mul]
        omega
      have hsign_eq :
          (sgn m (degNat i) * sgn pm.1 (degNat j) * sgn pm.2 (degNat i) *
            ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2 : ℤˣ) : ℤ) : ℂ)) =
          ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.2 pm.1 : ℤˣ) : ℤ) : ℂ) := by
        have hcast : ∀ e : ℕ, ((((-1 : ℤˣ) ^ e : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ e := fun e => by
          rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
            Int.cast_neg, Int.cast_one]
        dsimp only [sgn]
        rw [hcast, hcast, ← pow_add, ← pow_add, ← pow_add]
        have hmod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b hab => by
          rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add,
            pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_mul, one_mul, hab]
        exact hmod _ _ hpar_exp
      rw [mul_comm (((M i j).coeff pd.2).coeff pm.2)]
      have hsmul_u : ∀ (u : ℤˣ) (x : A), u • x = (((u : ℤ) : ℂ) : ℂ) • x := fun u x => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · rw [Units.smul_def, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul ℤ]
          refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
          rw [HahnSeries.coeff_neg, HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_neg,
            AddMonoidAlgebra.coeff_smul, Finsupp.neg_apply, Finsupp.smul_apply,
            smul_eq_mul, neg_one_mul]
      rw [hsmul_u, hsmul_u, smul_smul, hsign_eq]
  · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]

@[blueprint "HodgeAtoms.sum_mod2_sliceDeg"]
theorem sum_mod2_sliceDeg
    {ιX ιZ : ℕ → Type} {r : ℕ}
    (m : (Idx(ιX,ιZ,r)) →₀ ℕ) :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    (m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ)))) % 2 = (TauCeti.oddDegree p m : ℤ) % 2 := by
  intro K p sliceDeg
  have hdiff : Even ((m.sum fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) -
      (TauCeti.oddDegree p m : ℤ)) := by
    rw [oddDegree_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    cases i with
    | inl iX =>
      dsimp only [p, sliceDeg, Sum.elim]
      by_cases h1 : (iX.1 : ZMod 2) = 1
      · simp only [h1, ite_true]
        have hm1 : iX.1 % 2 = 1 := Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp h1)
        have hq : (iX.1 : ℤ) = 2 * ((iX.1 / 2 : ℕ) : ℤ) + 1 := by
          exact_mod_cast (by omega : iX.1 = 2 * (iX.1 / 2) + 1)
        refine ⟨(m (.inl iX) : ℤ) * (1 - ((iX.1 / 2 : ℕ) : ℤ) - 1), ?_⟩
        rw [hq]; ring
      · simp only [h1, ite_false, Nat.cast_zero, sub_zero]
        have hm0 : iX.1 % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one iX.1 with h0 | ho
          · exact h0
          · exact absurd (ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr ho)) h1
        have hq : (iX.1 : ℤ) = 2 * ((iX.1 / 2 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : iX.1 = 2 * (iX.1 / 2))
        refine ⟨(m (.inl iX) : ℤ) * (1 - ((iX.1 / 2 : ℕ) : ℤ)), ?_⟩
        rw [hq]; ring
    | inr iZ =>
      dsimp only [p, sliceDeg, Sum.elim]
      by_cases h1 : (iZ.1 : ZMod 2) = 1
      · simp only [h1, ite_true]
        have hm1 : iZ.1 % 2 = 1 := Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp h1)
        have hq : (iZ.1 : ℤ) = 2 * ((iZ.1 / 2 : ℕ) : ℤ) + 1 := by
          exact_mod_cast (by omega : iZ.1 = 2 * (iZ.1 / 2) + 1)
        refine ⟨(m (.inr iZ) : ℤ) * (-((iZ.2.1.val : ℤ) + ((iZ.1 / 2 : ℕ) : ℤ) + 1)), ?_⟩
        generalize hk : iZ.1 / 2 = k at hq ⊢
        push_cast; rw [hq]; ring
      · simp only [h1, ite_false, Nat.cast_zero, sub_zero]
        have hm0 : iZ.1 % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one iZ.1 with h0 | ho
          · exact h0
          · exact absurd (ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr ho)) h1
        have hq : (iZ.1 : ℤ) = 2 * ((iZ.1 / 2 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : iZ.1 = 2 * (iZ.1 / 2))
        refine ⟨(m (.inr iZ) : ℤ) * (-((iZ.2.1.val : ℤ) + ((iZ.1 / 2 : ℕ) : ℤ))), ?_⟩
        generalize hk : iZ.1 / 2 = k at hq ⊢
        push_cast; rw [hq]; ring
  obtain ⟨t, ht⟩ := hdiff
  omega

@[blueprint "HodgeAtoms.chamberAction_to_rw_conv"]
theorem chamberAction_to_rw_conv
    {K J Λ : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup Λ]
    (Wdeg : AddSubmonoid Λ)
    (p : K → ZMod 2) (degNat : K → ℕ) (eW : Wdeg →+ ℝ)
    (heW_pos : ∀ d, d ≠ 0 → 0 < eW d) (heW_fin : ∀ C : ℝ, {d | eW d < C}.Finite)
    (θ : J → ℤ) (coordinates : K → J →₀ ℂ)
    (hcoord_par : ∀ i a, coordinates i a ≠ 0 → (Odd (θ a) ↔ p i = 1))
    {H' : Type} [Ring H'] [Algebra ℂ H']
    (cL : K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (vL : K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial H')
    (outL : (Λ × ℤ) → (J →₀ ℕ) → Polynomial H')
    (valL : K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial H')
    (hActL : ∀ j, FourierChamberScalarAction θ (cL j) (vL j) (valL j))
    (houtL : outL = ∑ j, valL j)
    (hcW : ∀ j l mJ, l.1 ∉ Wdeg → cL j l mJ = 0)
    (hvW : ∀ j l mJ, l.1 ∉ Wdeg → vL j l mJ = 0)
    (hloC : ∀ j (d : Wdeg) mJ, ∃ lo : ℤ, ∀ k < lo, cL j (d.val, k) mJ = 0)
    (hloV : ∀ j (d : Wdeg) mJ, ∃ lo : ℤ, ∀ k < lo, vL j (d.val, k) mJ = 0)
    (ψ : H' →ₗ[ℂ] ℂ)
    (c_RW M_row : K → 𝒮(p, eW, LaurentSeries (LaurentPolynomial ℂ)))
    (f_ent : 𝒮(p, eW, LaurentSeries (LaurentPolynomial ℂ))) (deg_i : ℕ)
    (hM_row : ∀ j d m k z, ((((M_row j).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg_i)) *
        ψ ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => vL j (d.val, k) mJ) m).coeff z.toNat) else 0)
    (hc_row : ∀ j d m k z, ((((c_RW j).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then ((-1 : ℂ) ^ (TauCeti.oddDegree p m * degNat j)) *
        (finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => cL j (d.val, k) mJ) m).coeff z.toNat else 0)
    (hf_ent : ∀ d m k z, (((f_ent.coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg_i)) *
        ψ ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => outL (d.val, k) mJ) m).coeff z.toNat) else 0)
    (d : Wdeg) (m : K →₀ ℕ) (hm : OddSquarefree p m) :
    let sgn (n : K →₀ ℕ) (q : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p n * q)
    (f_ent.coeff d).coeff m =
      ∑ j, ∑ pd ∈ (finite_add_eq_of_energy heW_pos heW_fin d).toFinset,
        ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (sgn m deg_i * sgn pm.1 (degNat j) * sgn pm.2 deg_i) •
            (((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) •
              (((c_RW j).coeff pd.1).coeff pm.1 * ((M_row j).coeff pd.2).coeff pm.2)) := by
  intro sgn
  have hM_row : ∀ j d m k z, ((((M_row j).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg_i)) *
        (polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => vL j (d.val, k) mJ) m)).coeff z.toNat else 0 :=
    fun j d m k z => by rw [hM_row j d m k z, polyMapLinear_coeff]
  have hf_ent : ∀ d m k z, (((f_ent.coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg_i)) *
        (polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => outL (d.val, k) mJ) m)).coeff z.toNat else 0 :=
    fun d m k z => by rw [hf_ent d m k z, polyMapLinear_coeff]
  let supportJ : Finset J := Finset.univ.biUnion fun α => (coordinates α).support
  have hAd_d : ∀ q : Wdeg × Wdeg, q ∈ (finite_add_eq_of_energy heW_pos heW_fin d).toFinset ↔
      q.1 + q.2 = d := fun _ => Set.Finite.mem_toFinset _
  let Ad_d := (finite_add_eq_of_energy heW_pos heW_fin d).toFinset
  refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
  rw [hf_ent d m k z]
  have hRHS_z :
      (((∑ j, ∑ pd ∈ Ad_d, ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (sgn m deg_i * sgn pm.1 (degNat j) * sgn pm.2 deg_i) •
            (((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) •
              (((c_RW j).coeff pd.1).coeff pm.1 * ((M_row j).coeff pd.2).coeff pm.2))).coeff k).coeff z) =
      ∑ j, ∑ pd ∈ Ad_d, ∑ pm ∈ Finset.HasAntidiagonal.antidiagonal m,
        (sgn m deg_i * sgn pm.1 (degNat j) * sgn pm.2 deg_i) *
          ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2 : ℤˣ) : ℤ) : ℂ) *
          (((((c_RW j).coeff pd.1).coeff pm.1 * ((M_row j).coeff pd.2).coeff pm.2).coeff k).coeff z) := by
    simp_rw [HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun pd _ =>
      Finset.sum_congr rfl fun pm _ => ?_
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) with hu | hu
    · rw [hu]; simp
    · rw [hu]; simp
  rw [hRHS_z]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    have hsum_out : finiteSliceRestrictionCoefficient p coordinates (fun mJ => outL (d.val, k) mJ) m =
        ∑ j, finiteSliceRestrictionCoefficient p coordinates (fun mJ => valL j (d.val, k) mJ) m := by
      simp_rw [houtL, Finset.sum_apply, finiteSliceRestrictionCoefficient_def, Finset.smul_sum]
      exact Finset.sum_comm
    rw [hsum_out, polyMapLinear_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let baseLe : Finset (J →₀ ℕ) :=
      (supportJ.finsupp fun _ => Finset.range (Finsupp.degree m + 1)).filter
        (fun mJ => Finsupp.degree mJ ≤ Finsupp.degree m)
    choose loC_f hloC_f using hloC j
    choose loV_f hloV_f using hloV j
    let lo1 : ℤ := (Ad_d ×ˢ baseLe).fold min 0 fun p' => loC_f p'.1.1 p'.2
    let lo2 : ℤ := (Ad_d ×ˢ baseLe).fold min 0 fun p' => loV_f p'.1.2 p'.2
    have hlo1_le : ∀ pd ∈ Ad_d, ∀ mJ ∈ baseLe, lo1 ≤ loC_f pd.1 mJ := fun pd hpd mJ hmJ =>
      (Finset.fold_min_le _).2 (Or.inr ⟨(pd, mJ), Finset.mem_product.mpr ⟨hpd, hmJ⟩, le_rfl⟩)
    have hlo2_le : ∀ pd ∈ Ad_d, ∀ mJ ∈ baseLe, lo2 ≤ loV_f pd.2 mJ := fun pd hpd mJ hmJ =>
      (Finset.fold_min_le _).2 (Or.inr ⟨(pd, mJ), Finset.mem_product.mpr ⟨hpd, hmJ⟩, le_rfl⟩)
    let S_j : Finset ((Λ × ℤ) × (Λ × ℤ)) :=
      (Ad_d ×ˢ Finset.Icc lo1 (k - lo2)).image fun q => ((q.1.1.val, q.2), (q.1.2.val, k - q.2))
    have hS_j : ∀ l1 l2 : Λ × ℤ, l1 + l2 = (d.val, k) →
        (∃ mJ1, Finsupp.degree mJ1 ≤ Finsupp.degree m ∧
          (∀ a ∈ mJ1.support, ∃ i, coordinates i a ≠ 0) ∧ cL j l1 mJ1 ≠ 0) →
        (∃ mJ2, Finsupp.degree mJ2 ≤ Finsupp.degree m ∧
          (∀ a ∈ mJ2.support, ∃ i, coordinates i a ≠ 0) ∧ vL j l2 mJ2 ≠ 0) →
        (l1, l2) ∈ S_j := by
      rintro ⟨d1, k1⟩ ⟨d2, k2⟩ hsum ⟨mJ1, hdeg1, hsupp1, hc1⟩ ⟨mJ2, hdeg2, hsupp2, hv2⟩
      have hd1 : d1 ∈ Wdeg := by by_contra hnot; exact hc1 (hcW j (d1, k1) mJ1 hnot)
      have hd2 : d2 ∈ Wdeg := by by_contra hnot; exact hv2 (hvW j (d2, k2) mJ2 hnot)
      have hpd : ((⟨d1, hd1⟩ : Wdeg), (⟨d2, hd2⟩ : Wdeg)) ∈ Ad_d :=
        (hAd_d _).mpr (Subtype.ext (congrArg Prod.fst hsum))
      have hk12 : k1 + k2 = k := congrArg Prod.snd hsum
      have hmJ1_mem : mJ1 ∈ baseLe := by
        rw [Finset.mem_filter, Finset.mem_finsupp_iff]
        refine ⟨⟨fun a ha => ?_, fun a _ => Finset.mem_range.mpr (by
          have := Finsupp.le_degree a mJ1; omega)⟩, hdeg1⟩
        obtain ⟨i, hi⟩ := hsupp1 a ha
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi⟩
      have hmJ2_mem : mJ2 ∈ baseLe := by
        rw [Finset.mem_filter, Finset.mem_finsupp_iff]
        refine ⟨⟨fun a ha => ?_, fun a _ => Finset.mem_range.mpr (by
          have := Finsupp.le_degree a mJ2; omega)⟩, hdeg2⟩
        obtain ⟨i, hi⟩ := hsupp2 a ha
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi⟩
      have hk1_ge : lo1 ≤ k1 := by
        by_contra hlt; rw [not_le] at hlt
        exact hc1 (hloC_f ⟨d1, hd1⟩ mJ1 k1 (lt_of_lt_of_le hlt (hlo1_le _ hpd _ hmJ1_mem)))
      have hk2_ge : lo2 ≤ k2 := by
        by_contra hlt; rw [not_le] at hlt
        exact hv2 (hloV_f ⟨d2, hd2⟩ mJ2 k2 (lt_of_lt_of_le hlt (hlo2_le _ hpd _ hmJ2_mem)))
      refine Finset.mem_image.mpr ⟨((⟨d1, hd1⟩, ⟨d2, hd2⟩), k1),
        Finset.mem_product.mpr ⟨hpd, Finset.mem_Icc.mpr ⟨hk1_ge, by omega⟩⟩, ?_⟩
      simp [show k - k1 = k2 by omega]
    have hch := finiteSliceRestrictionCoefficient_chamberAction p θ coordinates hcoord_par
      (cL j) (vL j) (valL j) (hActL j) (d.val, k) m hm S_j hS_j
    rw [hch, polyMapLinear_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    have hS_inj : Set.InjOn (fun q : (Wdeg × Wdeg) × ℤ =>
        ((q.1.1.val, q.2), (q.1.2.val, k - q.2))) (Ad_d ×ˢ Finset.Icc lo1 (k - lo2) : Finset _) := by
      rintro ⟨⟨a1, a2⟩, k1⟩ _ ⟨⟨b1, b2⟩, k1'⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext (Prod.ext (Subtype.ext hEq.1.1) (Subtype.ext hEq.2.1)) hEq.1.2
    rw [Finset.sum_image (fun a ha b hb hEq => hS_inj ha hb hEq), Finset.sum_product]
    refine Finset.sum_congr rfl fun pd hpd => ?_
    have hpd_add : pd.1 + pd.2 = d := (hAd_d pd).mp hpd
    have hcond_if : ∀ k1 : ℤ, ((pd.1.val, k1) : Λ × ℤ) + (pd.2.val, k - k1) = (d.val, k) := by
      intro k1; apply Prod.ext
      · exact congrArg Subtype.val hpd_add
      · change k1 + (k - k1) = k; ring
    simp_rw [if_pos (hcond_if _), polyMapLinear_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pm hpm => ?_
    have hpm_le : Finsupp.degree pm.1 ≤ Finsupp.degree m ∧ Finsupp.degree pm.2 ≤ Finsupp.degree m := by
      have h1 := congrArg (Finsupp.degree : (K →₀ ℕ) →+ ℕ) (Finset.HasAntidiagonal.mem_antidiagonal.mp hpm)
      rw [map_add] at h1; omega
    have hpsi_mul : ∀ (P1 : Polynomial ℂ) (P2 : Polynomial H') (n0 : ℕ),
        (polyMapLinear ψ (P1.map (algebraMap ℂ H') * P2)).coeff n0 =
          (P1 * polyMapLinear ψ P2).coeff n0 := by
      intro P1 P2 n0
      rw [polyMapLinear_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun pz _ => ?_
      rw [Polynomial.coeff_map, polyMapLinear_coeff, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    have hterm_k1 : ∀ k1 : ℤ,
        sgn m deg_i * (polyMapLinear ψ
          (((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2) •
            ((finiteSliceRestrictionCoefficient p coordinates (fun mJ => cL j (pd.1.val, k1) mJ) pm.1).map
                (algebraMap ℂ H') *
              finiteSliceRestrictionCoefficient p coordinates (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2))).coeff z.toNat =
        (sgn m deg_i * sgn pm.1 (degNat j) * sgn pm.2 deg_i) *
          ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2 : ℤˣ) : ℤ) : ℂ) *
          ((((((c_RW j).coeff pd.1).coeff pm.1).coeff k1) *
            ((((M_row j).coeff pd.2).coeff pm.2).coeff (k - k1))).coeff z) := by
      intro k1
      have hsmul_u : ∀ (u : ℤˣ) (P : Polynomial H'),
          (polyMapLinear ψ (u • P)).coeff z.toNat =
            (((u : ℤ) : ℂ) * (polyMapLinear ψ P).coeff z.toNat) := fun u P => by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [polyMapLinear_coeff]
      rw [hsmul_u, hpsi_mul]
      have hLP : ((((((c_RW j).coeff pd.1).coeff pm.1).coeff k1) *
            ((((M_row j).coeff pd.2).coeff pm.2).coeff (k - k1))).coeff z) =
          (sgn pm.1 (degNat j) * sgn pm.2 deg_i) *
            ((finiteSliceRestrictionCoefficient p coordinates (fun mJ => cL j (pd.1.val, k1) mJ) pm.1) *
              polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
                (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2)).coeff z.toNat := by
        have h1 : ((((c_RW j).coeff pd.1).coeff pm.1).coeff k1) =
            (sgn pm.1 (degNat j) • finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => cL j (pd.1.val, k1) mJ) pm.1).toLaurent := by
          refine LaurentPolynomial.ext fun z' => ?_
          rw [hc_row j pd.1 pm.1 k1 z']
          by_cases hz' : 0 ≤ z'
          · rw [ite_eq_left hz']
            have hzn : (z'.toNat : ℤ) = z' := Int.toNat_of_nonneg hz'
            conv_rhs => rw [← hzn]
            rw [LaurentPolynomial.coeff_toLaurent_natCast, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          · rw [ite_eq_right hz']
            symm; by_contra hne
            have hmem : z' ∈ (sgn pm.1 (degNat j) • finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => cL j (pd.1.val, k1) mJ) pm.1).toLaurent.coeff.support :=
              Finsupp.mem_support_iff.mpr hne
            rw [LaurentPolynomial.support_coeff_toLaurent] at hmem
            obtain ⟨n', -, hn'⟩ := Finset.mem_map.mp hmem
            exact hz' (hn' ▸ Int.natCast_nonneg n')
        have h2 : ((((M_row j).coeff pd.2).coeff pm.2).coeff (k - k1)) =
            (sgn pm.2 deg_i • polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2)).toLaurent := by
          refine LaurentPolynomial.ext fun z' => ?_
          rw [hM_row j pd.2 pm.2 (k - k1) z']
          by_cases hz' : 0 ≤ z'
          · rw [ite_eq_left hz']
            have hzn : (z'.toNat : ℤ) = z' := Int.toNat_of_nonneg hz'
            conv_rhs => rw [← hzn]
            rw [LaurentPolynomial.coeff_toLaurent_natCast, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          · rw [ite_eq_right hz']
            symm; by_contra hne
            have hmem : z' ∈ (sgn pm.2 deg_i • polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2)).toLaurent.coeff.support :=
              Finsupp.mem_support_iff.mpr hne
            rw [LaurentPolynomial.support_coeff_toLaurent] at hmem
            obtain ⟨n', -, hn'⟩ := Finset.mem_map.mp hmem
            exact hz' (hn' ▸ Int.natCast_nonneg n')
        rw [h1, h2, ← map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
        conv_lhs => rw [← hzn]
        rw [LaurentPolynomial.coeff_toLaurent_natCast, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [hLP]
      have hsq1 : sgn pm.1 (degNat j) * sgn pm.1 (degNat j) = 1 := by
        dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsq2 : sgn pm.2 deg_i * sgn pm.2 deg_i = 1 := by
        dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← mul_assoc]
      calc sgn m deg_i * ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2 : ℤˣ) : ℤ) : ℂ) *
            ((finiteSliceRestrictionCoefficient p coordinates (fun mJ => cL j (pd.1.val, k1) mJ) pm.1) *
              polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
                (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2)).coeff z.toNat
          = sgn m deg_i * (sgn pm.1 (degNat j) * sgn pm.1 (degNat j)) *
              (sgn pm.2 deg_i * sgn pm.2 deg_i) *
              ((((-1 : ℤˣ) ^ TauCeti.koszulExponent p pm.1 pm.2 : ℤˣ) : ℤ) : ℂ) *
              ((finiteSliceRestrictionCoefficient p coordinates (fun mJ => cL j (pd.1.val, k1) mJ) pm.1) *
                polyMapLinear ψ (finiteSliceRestrictionCoefficient p coordinates
                  (fun mJ => vL j (pd.2.val, k - k1) mJ) pm.2)).coeff z.toNat := by
            rw [hsq1, hsq2, mul_one, mul_one]
        _ = _ := by ring
    rw [Finset.sum_congr rfl (fun k1 _ => hterm_k1 k1), ← Finset.mul_sum]
    congr 1
    have hsupp1 : (((c_RW j).coeff pd.1).coeff pm.1).support ⊆ Set.Ici lo1 := by
      intro k1 hk1
      rw [Set.mem_Ici]
      by_contra hlt; rw [not_le] at hlt
      apply (HahnSeries.mem_support _ _).mp hk1
      refine LaurentPolynomial.ext fun z' => ?_
      rw [hc_row j pd.1 pm.1 k1 z']
      split_ifs with hz'
      · have hR0 : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => cL j (pd.1.val, k1) mJ) pm.1 = 0 := by
          rw [finiteSliceRestrictionCoefficient_def]
          refine Finset.sum_eq_zero fun mJ hmJ => ?_
          have hmJ_mem : mJ ∈ baseLe := by
            rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hmJ ⊢
            refine ⟨⟨hmJ.1.1, fun a _ => Finset.mem_range.mpr (by
              have := Finsupp.le_degree a mJ; omega)⟩, by omega⟩
          rw [hloC_f pd.1 mJ k1 (lt_of_lt_of_le hlt (hlo1_le pd hpd mJ hmJ_mem)), smul_zero]
        rw [hR0, Polynomial.coeff_zero, mul_zero]; simp [AddMonoidAlgebra.coeff_zero]
      · rfl
    have hsupp2 : (((M_row j).coeff pd.2).coeff pm.2).support ⊆ Set.Ici lo2 := by
      intro k2 hk2
      rw [Set.mem_Ici]
      by_contra hlt; rw [not_le] at hlt
      apply (HahnSeries.mem_support _ _).mp hk2
      refine LaurentPolynomial.ext fun z' => ?_
      rw [hM_row j pd.2 pm.2 k2 z']
      split_ifs with hz'
      · have hR0 : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => vL j (pd.2.val, k2) mJ) pm.2 = 0 := by
          rw [finiteSliceRestrictionCoefficient_def]
          refine Finset.sum_eq_zero fun mJ hmJ => ?_
          have hmJ_mem : mJ ∈ baseLe := by
            rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hmJ ⊢
            refine ⟨⟨hmJ.1.1, fun a _ => Finset.mem_range.mpr (by
              have := Finsupp.le_degree a mJ; omega)⟩, by omega⟩
          rw [hloV_f pd.2 mJ k2 (lt_of_lt_of_le hlt (hlo2_le pd hpd mJ hmJ_mem)), smul_zero]
        rw [hR0, polyMapLinear_zero, Polynomial.coeff_zero, mul_zero]; simp [AddMonoidAlgebra.coeff_zero]
      · rfl
    rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    let x1 := ((c_RW j).coeff pd.1).coeff pm.1
    let x2 := ((M_row j).coeff pd.2).coeff pm.2
    let S_anti := Finset.antidiagonal x1.isPWO_support x2.isPWO_support k
    let S_img := (Finset.Icc lo1 (k - lo2)).image fun k1 : ℤ => (k1, k - k1)
    have hsub_anti : S_anti ⊆ S_img := by
      intro pk hpk
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hpk
      have hge1 : lo1 ≤ pk.1 := hsupp1 h1
      have hge2 : lo2 ≤ pk.2 := hsupp2 h2
      refine Finset.mem_image.mpr ⟨pk.1, Finset.mem_Icc.mpr ⟨hge1, by omega⟩, Prod.ext rfl (by omega)⟩
    have hsum_img : ∑ pk ∈ S_img, (x1.coeff pk.1 * x2.coeff pk.2).coeff z =
        ∑ k1 ∈ Finset.Icc lo1 (k - lo2), (x1.coeff k1 * x2.coeff (k - k1)).coeff z :=
      Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)
    rw [← hsum_img]
    symm
    refine Finset.sum_subset hsub_anti fun pk hpk hnot => ?_
    obtain ⟨k1, -, rfl⟩ := Finset.mem_image.mp hpk
    have hzero : x1.coeff k1 = 0 ∨ x2.coeff (k - k1) = 0 := by
      by_contra hboth; push Not at hboth
      exact hnot (Finset.mem_antidiagonal.mpr
        ⟨(HahnSeries.mem_support _ _).mpr hboth.1, (HahnSeries.mem_support _ _).mpr hboth.2,
          by ring⟩)
    change (x1.coeff k1 * x2.coeff (k - k1)).coeff z = 0
    rcases hzero with h0 | h0 <;> simp [h0, AddMonoidAlgebra.coeff_zero]
  · rw [if_neg hz]
    symm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun pd _ =>
      Finset.sum_eq_zero fun pm _ => ?_
    have hprod0 : (((((c_RW j).coeff pd.1).coeff pm.1 * ((M_row j).coeff pd.2).coeff pm.2).coeff k).coeff z) = 0 := by
      rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun pk _ => ?_
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun z1 _ => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun z2 _ => ?_
      by_cases hz1 : 0 ≤ z1
      · by_cases hz2 : 0 ≤ z2
        · have hne : z1 + z2 ≠ z := by omega
          simp [hne]
        · have h0 : ((((M_row j).coeff pd.2).coeff pm.2).coeff pk.2).coeff z2 = 0 := by
            rw [hM_row j pd.2 pm.2 pk.2 z2, if_neg hz2]
          simp [h0]
      · have h0 : ((((c_RW j).coeff pd.1).coeff pm.1).coeff pk.1).coeff z1 = 0 := by
          rw [hc_row j pd.1 pm.1 pk.1 z1, if_neg hz1]
        simp [h0]
    rw [hprod0, mul_zero]

@[blueprint "HodgeAtoms.blowup_chamberAction_restrict_zero"]
theorem blowup_chamberAction_restrict_zero
    {Λ J H' : Type} [AddCommGroup Λ] [LinearOrder J] [Ring H'] [Algebra ℂ H']
    (θ : J → ℤ)
    (c_f : Λ → (J →₀ ℕ) → Polynomial ℂ)
    (cT_f : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (vT valT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial H')
    (hcRe : FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) c_f cT_f)
    (hvZero : ∀ (lk : Λ × ℤ) mJ, lk.2 ≠ 0 → vT lk mJ = 0)
    (hAct : FourierChamberScalarAction θ cT_f vT valT) :
    FourierChamberScalarAction θ c_f (fun l mJ => vT (l, 0) mJ) (fun l mJ => valT (l, 0) mJ) := by
  rw [fourierChamberScalarAction_iff] at hAct ⊢
  intro l mJ
  obtain ⟨hfin, heq⟩ := hAct (l, 0) mJ
  let inc : ((Λ × (J →₀ ℕ)) × (Λ × (J →₀ ℕ))) →
      (((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ))) :=
    fun t => (((t.1.1, (0 : ℤ)), t.1.2), ((t.2.1, (0 : ℤ)), t.2.2))
  have hinc_inj : Function.Injective inc := by
    rintro ⟨⟨a1, m1⟩, ⟨a2, m2⟩⟩ ⟨⟨b1, n1⟩, ⟨b2, n2⟩⟩ h12
    simp only [inc, Prod.mk.injEq] at h12
    exact Prod.ext (Prod.ext h12.1.1.1 h12.1.2) (Prod.ext h12.2.1.1 h12.2.2)
  let termBig (t' : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ))) : Polynomial H' :=
    if t'.1.1 + t'.2.1 = (l, 0) ∧ t'.1.2 + t'.2.2 = mJ ∧ (∀ j, Odd (θ j) → mJ j ≤ 1) then
      have word := (t'.1.2.toMultiset.sort (· ≤ ·)) ++ (t'.2.2.toMultiset.sort (· ≤ ·))
      bulkKoszulSign θ word.get •
        ((cT_f t'.1.1 t'.1.2).map (algebraMap ℂ H') * vT t'.2.1 t'.2.2)
    else 0
  let termSmall (t : (Λ × (J →₀ ℕ)) × (Λ × (J →₀ ℕ))) : Polynomial H' :=
    if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = mJ ∧ (∀ j, Odd (θ j) → mJ j ≤ 1) then
      have word := (t.1.2.toMultiset.sort (· ≤ ·)) ++ (t.2.2.toMultiset.sort (· ≤ ·))
      bulkKoszulSign θ word.get •
        ((c_f t.1.1 t.1.2).map (algebraMap ℂ H') * vT (t.2.1, 0) t.2.2)
    else 0
  have hfin' : (Function.support termBig).Finite := by
    refine hfin.subset fun t ht => ?_
    rw [Function.mem_support] at ht ⊢
    intro h0
    by_cases hc : t.1.1 + t.2.1 = (l, 0) ∧ t.1.2 + t.2.2 = mJ ∧ ∀ j, Odd (θ j) → mJ j ≤ 1
    · simp only [hc, ite_true] at h0
      exact ht (by dsimp only [termBig]; simp only [hc, ite_true]; exact h0)
    · simp only [hc, ite_false] at h0
      exact ht (by dsimp only [termBig]; simp only [hc, ite_false])
  have heq' : valT (l, 0) mJ = ∑ᶠ t', termBig t' := by
    rw [heq]; congr 1; funext t'; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hterm_eq : ∀ t, termBig (inc t) = termSmall t := by
    intro t
    dsimp only [termBig, termSmall, inc]
    have hadd_iff : ((t.1.1, (0 : ℤ)) + (t.2.1, (0 : ℤ)) = (l, 0)) ↔ (t.1.1 + t.2.1 = l) := by
      simp [Prod.mk.injEq]
    have hcT_val : cT_f (t.1.1, 0) t.1.2 = c_f t.1.1 t.1.2 :=
      fourierCoefficientReindex_apply_of_injective hcRe
        (fun a b hab => congrArg Prod.fst hab) t.1.1 t.1.2
    by_cases hcond : t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = mJ ∧ ∀ a, Odd (θ a) → mJ a ≤ 1
    · rw [if_pos ⟨hadd_iff.mpr hcond.1, hcond.2⟩, if_pos hcond, hcT_val]
    · rw [if_neg (fun h' => hcond ⟨hadd_iff.mp h'.1, h'.2⟩), if_neg hcond]
  have hsupp_zero : ∀ t', termBig t' ≠ 0 → t'.1.1.2 = 0 ∧ t'.2.1.2 = 0 := by
    intro t' hne
    have h1 : cT_f t'.1.1 t'.1.2 ≠ 0 := by
      intro h0; apply hne; dsimp only [termBig]; split_ifs <;> simp [h0]
    have h2 : vT t'.2.1 t'.2.2 ≠ 0 := by
      intro h0; apply hne; dsimp only [termBig]; split_ifs <;> simp [h0]
    refine ⟨?_, ?_⟩
    · by_contra hne0
      exact h1 (fourierCoefficientReindex_eq_zero hcRe t'.1.1 t'.1.2
        fun a ha => False.elim (hne0 (congrArg Prod.snd ha).symm))
    · by_contra hne0
      exact h2 (hvZero t'.2.1 t'.2.2 hne0)
  have hfinSmall : (Function.support termSmall).Finite :=
    (hfin'.preimage (Set.injOn_of_injective hinc_inj)).subset fun t ht => by
      rw [Set.mem_preimage, Function.mem_support, hterm_eq t]
      exact Function.mem_support.mp ht
  refine ⟨hfinSmall.subset fun t ht => by
    rw [Function.mem_support] at ht ⊢
    exact fun h0 => ht (by convert h0 using 1), ?_⟩
  trans (∑ᶠ t, termSmall t)
  · rw [heq', finsum_eq_sum_of_support_subset _ (s := hfin'.toFinset)
      (fun x hx => hfin'.mem_toFinset.mpr hx)]
    let Fsrc := hfin'.toFinset.preimage inc (Set.injOn_of_injective hinc_inj)
    rw [finsum_eq_sum_of_support_subset _ (s := Fsrc) (fun t ht => by
      dsimp only [Fsrc]
      rw [Finset.mem_coe, Finset.mem_preimage, hfin'.mem_toFinset, Function.mem_support, hterm_eq t]
      exact Function.mem_support.mp ht)]
    symm
    refine Finset.sum_nbij' inc (fun t' => ((t'.1.1.1, t'.1.2), (t'.2.1.1, t'.2.2))) ?_ ?_ ?_ ?_ ?_
    · intro t ht; dsimp only [Fsrc] at ht; exact Finset.mem_preimage.mp ht
    · intro t' ht'
      have ⟨h01, h02⟩ := hsupp_zero t' (Function.mem_support.mp (hfin'.mem_toFinset.mp ht'))
      dsimp only [Fsrc]; rw [Finset.mem_preimage]
      have hEq : inc ((t'.1.1.1, t'.1.2), (t'.2.1.1, t'.2.2)) = t' := by
        rcases t' with ⟨⟨⟨a1, k1⟩, m1⟩, ⟨⟨a2, k2⟩, m2⟩⟩
        dsimp only at h01 h02; subst h01 h02; rfl
      rwa [hEq]
    · intro t _; rfl
    · intro t' ht'
      have ⟨h01, h02⟩ := hsupp_zero t' (Function.mem_support.mp (hfin'.mem_toFinset.mp ht'))
      rcases t' with ⟨⟨⟨a1, k1⟩, m1⟩, ⟨⟨a2, k2⟩, m2⟩⟩
      dsimp only at h01 h02; subst h01 h02; rfl
    · intro t _; exact (hterm_eq t).symm
  · rfl


end HodgeAtoms

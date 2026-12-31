module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.newton
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
namespace HodgeAtoms.QRR

/-- The logarithmic coefficients of a single-weight inverse twist are
the signed Newton polynomials after scaling by the inverse weight. -/
theorem twistParameter_newton {H : Type} [Ring H] [Algebra ℂ H]
    {r : ℕ} (f : MvPolynomial (Fin r) ℂ →ₐ[ℂ] H) (α : ℤ) (k : ℕ) (hk : k ≠ 0) :
    k • (-(twistParameter α k • f ((TauCeti.chernCharacterPolynomial r k).map
      (algebraMap ℚ ℂ)))) =
    ((α : ℂ)⁻¹)^k • f ((-1)^(k+1) * TauCeti.newtonMvPolynomial ℂ r k) := by
  have hfac : (k.factorial : ℂ) • f ((TauCeti.chernCharacterPolynomial r k).map
      (algebraMap ℚ ℂ)) = f (TauCeti.newtonMvPolynomial ℂ r k) := by
    rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial, map_mul,
      MvPolynomial.map_C, TauCeti.map_newtonMvPolynomial, ← MvPolynomial.algebraMap_eq,
      map_mul, AlgHom.commutes, ← Algebra.smul_def, map_inv₀, map_natCast,
      smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial : ℂ) ≠ 0)]
  rw [map_mul f, map_pow, map_neg, map_one, ← hfac]
  have hs (y : H) : (-1 : H)^(k+1) * y = (-1 : ℂ)^(k+1) • y := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [hs, twistParameter, ite_eq_right hk, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul,
    smul_smul, smul_smul, smul_smul, inv_pow]
  congr 1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ) (j+1)]
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Beyond the geometric dimension both the logarithm coefficient and
the Chern character vanish, so the weight formula holds at all indices. -/
theorem twistExponent_singleton_coeff (F : SmoothProjectiveComplexVariety)
    (α : ℤ) (hα : α ≠ 0) (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ) :
    (twistExponent F (W := {α}) (fun _ => V)).coeff k =
      twistParameter α k • bundleChernCharacter F V k := by
  let a : ↥({α} : Finset ℤ) := ⟨α, Finset.mem_singleton_self _⟩
  by_cases h : k ≤ TopologicalSpace.dim F.over.left
  · rw [twistExponent_coeff_le F _ (by simp [Ne.symm hα]) k h,
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    exact fun b _ hb => False.elim (hb (Subtype.ext (Finset.mem_singleton.mp b.2)))
  · rw [cohomology_eq_zero F (2*k) (by omega) _ (twistExponent_coeff_mem F _ k),
      cohomology_eq_zero F (2*k) (by omega) _ (bundleChernCharacter_mem F V k), smul_zero]

/-- For a single nonzero weight the inverse normalized twist has the
Chern classes as coefficients, scaled by inverse powers of the weight. -/
theorem twistCohomologyClass_singleton_coeff (F : SmoothProjectiveComplexVariety)
    (α : ℤ) (hα : α ≠ 0) (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ) :
    let r := V.rank (genericPoint F.scheme)
    let E : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, isConstantRank_rank_genericPoint V⟩
    (twistCohomologyClass F (W := {α}) (by simp [Ne.symm hα]) (fun _ => V) (-1)).coeff k =
      ((α : ℂ)⁻¹)^k • DirectSum.of (cohomologyPart F) (2*k)
        ((algebraicBundleSingularChernCharacter F.over r E ℂ).1 k) := by
  intro r E
  obtain ⟨f,hc,hch⟩ := bundle_chern_evaluation F V
  let P := -twistExponent F (W := {α}) (fun _ => V)
  have hnil : P ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
    dsimp only [P]
    rw [← neg_one_zsmul, smul_pow, twistExponent_pow_eq_zero, smul_zero]
  have hcentral (j : ℕ) (x : CohomologyRing F) : Commute x (P.coeff j) := by
    dsimp only [P]
    rw [Polynomial.coeff_neg]
    apply Commute.neg_right
    have hmem := twistExponent_coeff_mem F (W := {α}) (fun _ => V) j
    rw [DirectSum.summand_def] at hmem
    obtain ⟨v,hv⟩ := hmem
    rw [← hv]
    exact ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over) (even_two_mul j) v x
  have hz : P.coeff 0 = 0 := by
    dsimp only [P]
    rw [Polynomial.coeff_neg, twistExponent_singleton_coeff F α hα, twistParameter,
      ite_eq_left rfl, zero_smul, neg_zero]
  have hp (n : ℕ) (hn : n ≠ 0) : n • P.coeff n =
      ((α : ℂ)⁻¹)^n • f ((-1)^(n+1) * TauCeti.newtonMvPolynomial ℂ r n) := by
    dsimp only [P]
    rw [Polynomial.coeff_neg, twistExponent_singleton_coeff F α hα, hch]
    exact twistParameter_newton f α n hn
  rw [twistCohomologyClass_eq_sum, neg_one_smul, hc k]
  exact exp_coeff_eq_chernSeries f _ P _ hnil hcentral hz hp k

end HodgeAtoms.QRR

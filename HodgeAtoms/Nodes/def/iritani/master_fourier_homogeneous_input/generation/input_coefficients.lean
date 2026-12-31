module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight

public section

namespace HodgeAtoms

/-- The coefficients of the loop attached to a finite family of polynomial coefficients. -/
theorem loopOfCoefficients_coeff {ι H : Type*} [Fintype ι] [Ring H] [Module (Polynomial ℂ) H]
    (b : ι → H) (c : (ι × ℕ) →₀ Polynomial ℂ) (n : ℕ) :
    (c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2).coeff n =
      ∑ i, c (i, n) • b i := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (fun t => by rw [zero_smul, Polynomial.C_0, zero_mul])
      (fun t x y => by rw [add_smul, Polynomial.C_add, add_mul]), Polynomial.coeff_add, hf, hg,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  | single t a =>
    rw [Finsupp.sum_single_index (by rw [zero_smul, Polynomial.C_0, zero_mul]),
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single t.1 (fun i _ hi => by
        rw [Finsupp.single_eq_of_ne (fun h' => hi (congrArg Prod.fst h')), zero_smul])
        (fun h' => absurd (Finset.mem_univ _) h'), h, Finsupp.single_eq_same]
    · exact (Finset.sum_eq_zero fun i _ => by
        rw [Finsupp.single_eq_of_ne (fun h' => h (congrArg Prod.snd h')), zero_smul]).symm

/-- If the loop of a finite family of polynomial coefficients is, up to a sign, a combination of
fixed classes with scalar polynomial coefficients, then the coefficients are the same combination of
the coordinates of these classes. -/
theorem coefficients_eq_of_loop {H : Type*} [Ring H] [Module (Polynomial ℂ) H] [Module ℂ H]
    {N K : ℕ} (hC : ∀ (z : ℂ) (x : H), z • x = Polynomial.C z • x)
    (b : Module.Basis (Fin N) (Polynomial ℂ) H) (s : ℤ) (hs : s * s = 1)
    (c : (Fin N × ℕ) →₀ Polynomial ℂ) (u : Polynomial H)
    (hu : s • (c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2) = u)
    (f : Fin K → Polynomial ℂ) (lifts : Fin K → H)
    (hf : ∀ n, u.coeff n = ∑ i, (f i).coeff n • lifts i) (a : Fin N) (n : ℕ) :
    c (a, n) = ∑ i, Polynomial.C ((s • f i).coeff n) * b.repr (lifts i) a := by
  have h1 : (c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2) = s • u := by
    rw [← hu, smul_smul, hs, one_smul]
  have h2 : ∑ i, c (i, n) • b i = s • ∑ i, (f i).coeff n • lifts i := by
    rw [← loopOfCoefficients_coeff (fun i => b i) c n, h1, Polynomial.coeff_smul, hf]
  have h3 : c (a, n) = b.repr (∑ i, c (i, n) • b i) a := by
    rw [Module.Basis.repr_sum_self]
  rw [h3, h2, map_zsmul, Finsupp.smul_apply, map_sum, Finsupp.finsetSum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC, map_smul, Finsupp.smul_apply, smul_eq_mul, Polynomial.coeff_smul, map_zsmul,
    smul_mul_assoc]

/-- Scalar series indexed by the bulk monomials of the enumeration, reindexed by the monomials in the
original variables and changed by signs, keep their weight. -/
theorem fourierChamberScalarWeight_of_monomials {D J : Type} [DecidableEq J]
    (e : J ≃ {a : ℕ // 0 < a}) (degI : {a : ℕ // 0 < a} → ℕ) (θ : J → ℤ)
    (hθ : ∀ a, θ (e.symm a) = 2 - (degI a : ℤ)) (wt nov : D → ℤ) (hwt : ∀ d, wt d = nov d)
    (s : (J →₀ ℕ) → ℤ) (w : ℤ) (deg : ℕ) (c : D → BulkMonomialIndex degI → Polynomial ℂ)
    (hc : ∀ d mb k, (c d mb).coeff k ≠ 0 → (deg : ℤ) + 2 * (k : ℤ) =
      w - nov d - (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)
    (c' : D → (J →₀ ℕ) → Polynomial ℂ)
    (hc' : ∀ d m (hm : monomialOddSquarefree e degI m),
      c' d m = s m • c d (monomialEquiv e degI ⟨m, hm⟩))
    (hc0 : ∀ d m, ¬ monomialOddSquarefree e degI m → c' d m = 0) :
    FourierChamberScalarWeight Set.univ wt θ (w - deg) c' := by
  classical
  rw [fourierChamberScalarWeight_iff]
  refine ⟨fun d m h => ?_, fun d m k hk => ?_⟩
  · refine hc0 d m fun hm => ?_
    rcases h with h | ⟨j, hj, hj'⟩
    · exact h (Set.mem_univ d)
    · refine absurd ((monomialOddSquarefree_iff e degI m).mp hm j ?_) (not_le.mpr hj')
      have h1 := hθ (e j)
      rw [Equiv.symm_apply_apply] at h1
      rw [h1, Int.odd_iff] at hj
      rw [Nat.odd_iff]
      omega
  · by_cases hm : monomialOddSquarefree e degI m
    · rw [hc' d m hm, Polynomial.coeff_smul] at hk
      have h1 := hc d _ k fun h0 => hk (by rw [h0, smul_zero])
      have h2 := monomialEquiv_symm_weight e degI θ hθ (monomialEquiv e degI ⟨m, hm⟩)
      rw [Equiv.symm_apply_apply] at h2
      rw [hwt]
      have h3 : m.sum (fun a n => (n : ℤ) * θ a) =
        (CountableSuperPolynomialAlgebra.monomialBidegree degI (monomialEquiv e degI ⟨m, hm⟩)).1 := h2
      rw [h3]
      linarith
    · exact absurd (by rw [hc0 d m hm, Polynomial.coeff_zero]) hk

end HodgeAtoms

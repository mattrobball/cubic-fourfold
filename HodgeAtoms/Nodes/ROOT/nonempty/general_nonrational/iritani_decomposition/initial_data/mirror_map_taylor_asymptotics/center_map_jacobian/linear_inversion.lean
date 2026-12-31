module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.marked_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree_zero

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical

/-- Lowest value of an ordinary Fourier solution. Take a finite combination over one-letter bulk
monomials. If the combined parameter and input vanish at all exponents `(0, k)` with `k < k₀`,
then at `(0, k₀)` the combined value is the combined input at loop exponents `z ≥ 0` and the
combined parameter at `z = -1`. -/
@[blueprint "ordinary_fourier_solution_lowest_value"]
theorem ordinaryFourierSolution_lowest_value (Y : SmoothProjectiveComplexVariety)
    {Lam J : Type} [AddCommMonoid Lam] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Lam × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : Lam × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : Lam × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : Lam × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (Q : AddSubmonoid Lam)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b = 0 → a = 0 ∧ b = 0)
    (hexQ : ∀ d, (exponent d).1 ∈ Q)
    (hex0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (hsupp : ∀ (l : Lam) (k : ℤ) (m : J →₀ ℕ), l ∉ Q → τ (l, k) m = 0 ∧ v (l, k) m = 0)
    (h0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0 ∧ v (0, k) 0 = if k = 0 then 1 else 0)
    (x : J →₀ ℂ) (k₀ : ℤ)
    (hP : ∀ k < k₀, x.sum (fun j c => c • τ (0, k) (Finsupp.single j 1)) = 0 ∧
      x.sum (fun j c => c • v (0, k) (Finsupp.single j 1)) = 0) (z : ℤ) (hz : -1 ≤ z) :
    x.sum (fun j c => c • out (0, k₀) (Finsupp.single j 1) z) =
      (if 0 ≤ z then
        (x.sum fun j c => c • v (0, k₀) (Finsupp.single j 1)).coeff z.toNat else 0) +
      (if z = -1 then x.sum fun j c => c • τ (0, k₀) (Finsupp.single j 1) else 0) := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  obtain ⟨B, cor, hIn, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree
    exponent character τ v out).mp hVal
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  have hout : x.sum (fun j c => c • out (0, k₀) (Finsupp.single j 1) z) =
      x.sum fun j c => c • ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ v (0, k₀) (Finsupp.single j 1) z t :=
    Finset.sum_congr rfl fun j _ => congrArg (x j • ·)
      (hall N b deg hdeg (0, k₀) (Finsupp.single j 1) z).2
  let t' : Lam × ℤ → Bool → H := fun l f =>
    cond f (x.sum fun j c => c • τ l (Finsupp.single j 1)) (τ l 0)
  let v' : Lam × ℤ → Bool → Polynomial H := fun l f =>
    cond f (x.sum fun j c => c • v l (Finsupp.single j 1)) (v l 0)
  let W : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × ((Lam × ℤ) × Bool) ×
      List (Fin N × ((Lam × ℤ) × Bool)) → H := fun s =>
    if exponent s.1 + (s.2.2.2.1.1 + (s.2.2.2.2.map fun y => y.2.1).sum) ≠ (0, k₀) ∨
        (s.2.2.2.1.2 :: s.2.2.2.2.map fun y => y.2.2).count true ≠ 1 ∨ (s.2.1 : ℤ) < z ∨
        ¬ (s.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) then 0
    else (character s.1 * (b.repr ((v' s.2.2.2.1.1 s.2.2.2.1.2).coeff s.2.1) s.2.2.1 *
        (s.2.2.2.2.map fun y => b.repr (t' y.2.1 y.2.2) y.1).prod)) •
      genusZeroFundamentalSolution B b (fun i => decide (deg i % 2 = 1)) cor (b s.2.2.1)
        (decide (deg s.2.2.1 % 2 = 1)) s.1
        ((s.2.2.2.2.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
        ((s.2.1 : ℤ) - z).toNat
  rw [hout, sum_finsum_rawTerm_single bulkDegree exponent character b deg B cor τ v (0, k₀) z x
    t' v' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun j => (hall N b deg hdeg (0, k₀) (Finsupp.single j 1) z).1) W
    (fun _ _ _ _ _ _ => by dsimp only [W]; split_ifs <;> rfl)]
  refine finsum_marked_lowest exponent character b (fun i => decide (deg i % 2 = 1)) B cor
    ?_ ?_ ?_ Q hQ hexQ hex0 hex00 hchar t' v' k₀ ?_ ?_ ?_ z hz W (fun _ _ _ _ _ _ => rfl)
  · intro x y
    refine LinearMap.ext fun w => ?_
    rw [cor_zero_pair Y B cor hIn, ite_eq_left rfl]
  · intro y
    have h := congrArg (· * y) (b.sum_repr 1)
    rw [one_mul, Finset.sum_mul] at h
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h
    exact (smul_mul_assoc _ _ _).symm
  · intro a ha
    have hda : deg a = 0 := by
      by_contra hne
      exact ha (basis_coord_eq_zero_of_deg_ne b deg hdeg 1 0
        ⟨_, one_ordinaryCohomologyRing _⟩ a hne)
    simp [hda]
  · intro l k f hl
    have h := fun m => hsupp l k m hl
    cases f
    · exact h 0
    · exact ⟨Finset.sum_eq_zero fun j _ =>
          (congrArg (x j • ·) (h (Finsupp.single j 1)).1).trans (smul_zero _),
        Finset.sum_eq_zero fun j _ =>
          (congrArg (x j • ·) (h (Finsupp.single j 1)).2).trans (smul_zero _)⟩
  · exact h0
  · exact hP

/-- Converse of the lowest-value formula: if a finite combination over one-letter bulk monomials of
the values of an ordinary Fourier solution vanishes at all exponents `(0, k)` with `k < K` and at
all loop exponents, then the same combinations of the parameter and of the input vanish there. -/
@[blueprint "ordinary_fourier_solution_linear_vanishing"]
theorem ordinaryFourierSolution_linear_vanishing (Y : SmoothProjectiveComplexVariety)
    {Lam J : Type} [AddCommMonoid Lam] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Lam × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : Lam × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : Lam × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : Lam × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (Q : AddSubmonoid Lam)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b = 0 → a = 0 ∧ b = 0)
    (hexQ : ∀ d, (exponent d).1 ∈ Q)
    (hex0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (hsupp : ∀ (l : Lam) (k : ℤ) (m : J →₀ ℕ), l ∉ Q → τ (l, k) m = 0 ∧ v (l, k) m = 0)
    (hlow : ∀ j : J, ∃ n : ℕ, ∀ k : ℤ, k < -(n : ℤ) →
      τ (0, k) (Finsupp.single j 1) = 0 ∧ v (0, k) (Finsupp.single j 1) = 0)
    (h0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0 ∧ v (0, k) 0 = if k = 0 then 1 else 0)
    (x : J →₀ ℂ) (K : ℤ)
    (hvan : ∀ k < K, ∀ z : ℤ,
      x.sum (fun j c => c • out (0, k) (Finsupp.single j 1) z) = 0) :
    ∀ k < K, x.sum (fun j c => c • τ (0, k) (Finsupp.single j 1)) = 0 ∧
      x.sum (fun j c => c • v (0, k) (Finsupp.single j 1)) = 0 := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let T : ℤ → H := fun k => x.sum (fun j c => c • τ (0, k) (Finsupp.single j 1))
  let V : ℤ → Polynomial H := fun k => x.sum (fun j c => c • v (0, k) (Finsupp.single j 1))
  have claim : ∀ k₀ : ℤ, (∀ k' < k₀, T k' = 0 ∧ V k' = 0) → ∀ z : ℤ, -1 ≤ z →
      x.sum (fun j c => c • out (0, k₀) (Finsupp.single j 1) z) =
        (if 0 ≤ z then (V k₀).coeff z.toNat else 0) + (if z = -1 then T k₀ else 0) :=
    fun k₀ hP z hz => ordinaryFourierSolution_lowest_value Y bulkDegree exponent character τ v out
      hVal Q hQ hexQ hex0 hex00 hchar hsupp h0 x k₀ hP z hz
  -- A lower bound for the `hlow` thresholds on the finite support of `x`.
  have hbdd : ∃ N₀ : ℕ, ∀ j ∈ x.support, ∀ k : ℤ, k < -((N₀ : ℤ) + 1) →
      τ (0, k) (Finsupp.single j 1) = 0 ∧ v (0, k) (Finsupp.single j 1) = 0 := by
    choose n hn using hlow
    refine ⟨∑ j ∈ x.support, n j, fun j hj k hk => ?_⟩
    have hle : n j ≤ ∑ j' ∈ x.support, n j' :=
      Finset.single_le_sum (f := fun j' => n j') (fun _ _ => Nat.zero_le _) hj
    have hleZ : (n j : ℤ) ≤ ((∑ j' ∈ x.support, n j') : ℤ) := by exact_mod_cast hle
    exact hn j k (by omega)
  obtain ⟨N₀, hN₀⟩ := hbdd
  let kb : ℤ := -((N₀ : ℤ) + 1)
  have hP_lt : ∀ k' : ℤ, k' < kb → T k' = 0 ∧ V k' = 0 := by
    intro k' hk'
    have hmem : ∀ j ∈ x.support,
        τ (0, k') (Finsupp.single j 1) = 0 ∧ v (0, k') (Finsupp.single j 1) = 0 :=
      fun j hj => hN₀ j hj k' hk'
    constructor
    · simp only [T, Finsupp.sum]
      exact Finset.sum_eq_zero fun j hj => by
        by_cases hjs : j ∈ x.support
        · rw [(hmem j hjs).1, smul_zero]
        · rw [Finsupp.notMem_support_iff.mp hjs, zero_smul]
    · simp only [V, Finsupp.sum]
      exact Finset.sum_eq_zero fun j hj => by
        by_cases hjs : j ∈ x.support
        · rw [(hmem j hjs).2, smul_zero]
        · rw [Finsupp.notMem_support_iff.mp hjs, zero_smul]
  -- From a polynomial whose coefficients all vanish, the polynomial vanishes.
  have hpoly_zero : ∀ p : Polynomial H, (∀ n : ℕ, p.coeff n = 0) → p = 0 := by
    intro p hp
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    exact hp n
  -- Successor step from the claim and `hvan`.
  have hstep : ∀ k : ℤ, (∀ k' < k, T k' = 0 ∧ V k' = 0) → k < K → T k = 0 ∧ V k = 0 := by
    intro k hP hkK
    have hc := claim k hP
    constructor
    · have h := hvan k hkK (-1)
      rw [hc (-1) (by omega)] at h
      simp at h
      exact h
    · refine hpoly_zero (V k) fun n => ?_
      have h := hvan k hkK (n : ℤ)
      rw [hc (n : ℤ) (by omega)] at h
      simp at h
      exact h
  have hint : ∀ n : ℕ, ∀ k : ℤ, k < kb + n → k < K → T k = 0 ∧ V k = 0 := by
    intro n
    induction n with
    | zero => exact fun k hk _ => hP_lt k (by simpa using hk)
    | succ n ih =>
      intro k hk hkK
      exact hstep k (fun k' hk' => ih k' (by push_cast at hk; omega) (hk'.trans hkK)) hkK
  intro k hk
  exact hint (k - kb + 1).toNat k (by omega) hk

end HodgeAtoms

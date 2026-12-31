module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Algebra.BigOperators.Finprod

public import Mathlib.Data.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.degree_two_letters
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- For an isolated decomposition of a translated index in the weighted star product, a leading input coefficient c times the unit gives constant loop coefficient c times the weighted letter. The character is normalized at zero and the basis is homogeneous. -/
theorem comparisonAux_star
    (Y : SmoothProjectiveComplexVariety)
    {G J : Type} [AddCommGroup G] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → G × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (hch : character 0 = 1) (hex : exponent 0 = 0)
    (η : G × ℤ →+ ℂ)
    (τ : G × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : G × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : ℤ) (c : ℂ) (hv : (v (0, a) 0).coeff 0 = c • 1)
    (l : G × ℤ) (m : J →₀ ℕ)
    (hiso :
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (ψ φ : (G × ℤ) × (J →₀ ℕ)) (xs : List ((G × ℤ) × (J →₀ ℕ))),
        (exponent d, 0) + ψ + φ + xs.sum = ((l.1, l.2 + a), m) →
        v ψ.1 ψ.2 ≠ 0 → η φ.1 ≠ 0 → τ φ.1 φ.2 ≠ 0 →
        (∀ x ∈ xs, τ x.1 x.2 ≠ 0) →
        d = 0 ∧ ψ = ((0, a), 0) ∧ φ = (l, m) ∧ xs = []) :
    (bulkStarFamily Y theta exponent character b deg B cor τ 0 (divisorLetterFamily η 0 τ)
      v (l.1, l.2 + a) m).coeff 0 = c • (η l • τ l m) := by
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let S : Type := effectiveNumericalCurveClasses Y.structureMap ×
      ((G × ℤ) × (J →₀ ℕ)) × ((G × ℤ) × (J →₀ ℕ)) ×
      List ((G × ℤ) × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ
  let g : Fin N × ℕ → S := fun p =>
    (0, (((0 : G), a), (0 : J →₀ ℕ)), (l, m), ([] : List ((G × ℤ) × (J →₀ ℕ))),
      (0 : Fin N →₀ ℕ), p.1, p.2)
  let T : Finset (Fin N × ℕ) :=
    (Finset.univ : Finset (Fin N)) ×ˢ insert 0 (v ((0 : G), a) 0).support
  rw [bulkStarFamily_def]
  let F : (effectiveNumericalCurveClasses Y.structureMap ×
      ((G × ℤ) × (J →₀ ℕ)) × ((G × ℤ) × (J →₀ ℕ)) ×
      List ((G × ℤ) × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ) → Polynomial HC := fun s =>
    if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((l.1, l.2 + a), m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign theta 0 deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        (b.repr (divisorLetterFamily η 0 τ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0
  refine (congrArg (fun p : Polynomial HC => p.coeff 0)
    (finsum_congr (g := F) ?_)).trans ?_
  · intro s
    dsimp only [F]
    by_cases h :
        (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((l.1, l.2 + a), m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hsupp : Function.support F ⊆ ↑(T.image g) := by
    intro s hs
    rw [Function.mem_support] at hs
    rcases s with ⟨d, ψ, φ, Λ, P, i, k⟩
    dsimp only [F] at hs
    by_cases hguard :
        (exponent d, 0) + ψ + φ + Λ.sum = ((l.1, l.2 + a), m) ∧
        (P.toMultiset.sort (· ≤ ·)).length = Λ.length
    · rw [ite_eq_left hguard] at hs
      have hscalar_ne :
          (character d * bulkStarFamilySign theta 0 deg ψ φ Λ P *
            ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map
              fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
            (b.repr (divisorLetterFamily η 0 τ φ.1 φ.2)) i) ≠ 0 := by
        intro h0
        apply hs
        rw [h0, zero_smul]
      have hmono_ne :
          Polynomial.monomial k
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1))
              ((v ψ.1 ψ.2).coeff k) d P) ≠ 0 := by
        intro h0
        apply hs
        rw [h0, smul_zero]
      obtain ⟨hleft, hreprφ⟩ := mul_ne_zero_iff.mp hscalar_ne
      obtain ⟨_, hprod⟩ := mul_ne_zero_iff.mp hleft
      have hzip : ∀ p ∈ Λ.zip (P.toMultiset.sort (· ≤ ·)),
          (b.repr (τ p.1.1 p.1.2)) p.2 ≠ 0 := by
        intro p hp h0
        apply hprod
        exact List.prod_eq_zero (h0 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hΛne : ∀ x ∈ Λ, τ x.1 x.2 ≠ 0 := by
        intro x hx
        obtain ⟨idx, hidx, hxidx⟩ := List.mem_iff_getElem.mp hx
        have hlenzip : idx < (Λ.zip (P.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip]
          exact lt_min hidx (hguard.2.symm ▸ hidx)
        have hz := hzip ((Λ.zip (P.toMultiset.sort (· ≤ ·)))[idx]'hlenzip)
          (List.getElem_mem hlenzip)
        rw [List.getElem_zip, hxidx] at hz
        intro h0
        exact hz (by simp [h0])
      have hφfam : (b.repr (η φ.1 • τ φ.1 φ.2)) i ≠ 0 := by
        rw [divisorLetterFamily_def] at hreprφ
        simpa using hreprφ
      have hφη : η φ.1 ≠ 0 := by
        intro h0
        apply hφfam
        rw [map_smul, Finsupp.smul_apply, h0]
        simp
      have hφτ_repr : (b.repr (τ φ.1 φ.2)) i ≠ 0 := by
        intro h0
        apply hφfam
        rw [map_smul, Finsupp.smul_apply, h0]
        simp
      have hφτ : τ φ.1 φ.2 ≠ 0 := fun h0 => hφτ_repr (by simp [h0])
      have hcoeff : (v ψ.1 ψ.2).coeff k ≠ 0 := by
        intro h0
        apply hmono_ne
        rw [h0, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn
          (b i) (decide (deg i % 2 = 1)) d P]
        simp
      have hvpoly : v ψ.1 ψ.2 ≠ 0 := by
        intro h0
        apply hcoeff
        rw [h0]
        simp
      obtain ⟨hd0, hψeq, hφeq, hΛeq⟩ :=
        hiso d ψ φ Λ hguard.1 hvpoly hφη hφτ hΛne
      have hlen0 : (P.toMultiset.sort (· ≤ ·)).length = 0 := by
        simpa [hΛeq] using hguard.2
      have hP0 : P = 0 := by
        have hcard : Multiset.card P.toMultiset = 0 := by
          simpa [Multiset.length_sort] using hlen0
        have hmulti : P.toMultiset = 0 := Multiset.card_eq_zero.mp hcard
        ext j
        by_contra hj
        have hmem : j ∈ P.toMultiset :=
          (Finsupp.mem_toMultiset P j).mpr (Finsupp.mem_support_iff.mpr hj)
        rw [hmulti] at hmem
        exact absurd hmem (by simp)
      have hkeq : (v ((0 : G), a) 0).coeff k ≠ 0 := by
        simpa [hψeq] using hcoeff
      have hEmem : k ∈ insert 0 (v ((0 : G), a) 0).support :=
        Finset.mem_insert_of_mem (Polynomial.mem_support_iff.mpr hkeq)
      have hseq : (d, ψ, φ, Λ, P, i, k) = g (i, k) := by
        dsimp only [g]
        rw [hd0, hψeq, hφeq, hΛeq, hP0]
      refine Finset.mem_coe.mpr ?_
      rw [hseq]
      exact Finset.mem_image.mpr ⟨(i, k),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hEmem⟩, rfl⟩
    · rw [ite_eq_right hguard] at hs
      exact absurd rfl hs
  have hinj : Set.InjOn g (T : Set (Fin N × ℕ)) := by
    intro p _ q _ hpq
    have h2 : p.2 = q.2 := by
      have := congrArg (fun s : S => s.2.2.2.2.2.2) hpq
      simpa [g] using this
    have h1 : p.1 = q.1 := by
      have := congrArg (fun s : S => s.2.2.2.2.2.1) hpq
      simpa [g] using this
    exact Prod.ext h1 h2
  rw [finsum_eq_sum_of_support_subset F hsupp, Polynomial.finsetSum_coeff,
    Finset.sum_image hinj]
  dsimp only [T]
  rw [Finset.sum_product]
  have hcoeffg : ∀ (i : Fin N) (k : ℕ),
      (F (g (i, k))).coeff 0 =
        if k = 0 then
          (b.repr (divisorLetterFamily η 0 τ l m) i) •
            bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1))
              ((v ((0 : G), a) 0).coeff k) 0 0
        else 0 := by
    intro i k
    have hsign :
        bulkStarFamilySign theta 0 deg (((0 : G), a), (0 : J →₀ ℕ))
          (l, m) ([] : List ((G × ℤ) × (J →₀ ℕ))) (0 : Fin N →₀ ℕ) = 1 := by
      rw [bulkStarFamilySign_of_even theta 0 (by simp : Even (0 : ℤ))]
      rw [bulkStarSignIn_def]
      have hword :
          (((((0 : G), a), (0 : J →₀ ℕ)) :: (l, m) ::
            ([] : List ((G × ℤ) × (J →₀ ℕ)))).flatMap fun x =>
              x.2.toMultiset.sort (· ≤ ·)) =
            (((0 : J →₀ ℕ).toMultiset.sort (· ≤ ·)) ++
              m.toMultiset.sort (· ≤ ·)) := by
        simp
      rw [hword]
      have hk : bulkKoszulSign theta
          (((0 : J →₀ ℕ).toMultiset.sort (· ≤ ·)) ++
            m.toMultiset.sort (· ≤ ·)).get = 1 := by
        have h0 : ((0 : J →₀ ℕ).toMultiset.sort (· ≤ ·)) = [] := by simp
        rw [h0, List.nil_append]
        exact bulkKoszulSign_sort_get theta m
      rw [hk]
      simp
    have hguard_g :
        (exponent 0, (0 : J →₀ ℕ)) + (((0 : G), a), (0 : J →₀ ℕ)) + (l, m) +
          ([] : List ((G × ℤ) × (J →₀ ℕ))).sum = ((l.1, l.2 + a), m) ∧
        (((0 : Fin N →₀ ℕ).toMultiset.sort (· ≤ ·)).length =
          ([] : List ((G × ℤ) × (J →₀ ℕ))).length) := by
      constructor
      · rw [hex]
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [add_comm]
        · simp
      · simp
    dsimp only [F, g]
    rw [ite_eq_left hguard_g, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial_apply]
    by_cases hk : k = 0
    · simp [hk, hch, hsign]
    · simp [hk]
  simp_rw [hcoeffg]
  have hinner : ∀ i : Fin N,
      (∑ k ∈ insert 0 (v ((0 : G), a) 0).support,
        if k = 0 then
          (b.repr (divisorLetterFamily η 0 τ l m) i) •
            bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1))
              ((v ((0 : G), a) 0).coeff k) 0 0
        else 0) =
      (b.repr (divisorLetterFamily η 0 τ l m) i) •
        bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) (c • 1) 0 0 := by
    intro i
    rw [Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_insert_self 0 _)]
    rw [hv]
  simp_rw [hinner]
  have hlin : ∀ (i : Fin N) (s : Finset (Fin N)) (g' : Fin N → ℂ),
      bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (∑ t ∈ s, g' t • b t) 0 0 =
      ∑ t ∈ s, g' t • bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (b t) 0 0 := by
    intro i s g'
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn (b i)
          (decide (deg i % 2 = 1)) 0 0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          bulkProdOrd_add_right Y b (fun t => decide (deg t % 2 = 1)) B cor hIn
            (b i) (decide (deg i % 2 = 1)) (g' a • b a)
            (∑ t ∈ s, g' t • b t) 0 0,
          bulkProdOrd_smul_right Y b (fun t => decide (deg t % 2 = 1)) B cor hIn
            (b i) (decide (deg i % 2 = 1)) (g' a) (b a) 0 0]
        rw [ih]
  have hone : ∀ i : Fin N,
      bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (1 : HC) 0 0 = b i := by
    intro i
    calc bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) (1 : HC) 0 0
        = bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b i) (decide (deg i % 2 = 1))
            (∑ t : Fin N, (b.repr (1 : HC)) t • b t) 0 0 := by
              rw [b.sum_repr (1 : HC)]
      _ = ∑ t : Fin N, (b.repr (1 : HC)) t •
            bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1)) (b t) 0 0 := by
              simpa using hlin i Finset.univ (fun t => (b.repr (1 : HC)) t)
      _ = ∑ t : Fin N, (b.repr (1 : HC)) t • (b i * b t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [bulkProdOrd_zero Y b deg hb B cor hIn i t]
      _ = b i := by
              calc ∑ t : Fin N, (b.repr (1 : HC)) t • (b i * b t)
                  = ∑ t : Fin N, b i * ((b.repr (1 : HC)) t • b t) := by
                      refine Finset.sum_congr rfl fun t _ => ?_
                      exact (Algebra.mul_smul_comm ((b.repr (1 : HC)) t)
                        (b i) (b t)).symm
                _ = b i * ∑ t : Fin N, (b.repr (1 : HC)) t • b t := by
                      rw [Finset.mul_sum]
                _ = b i * 1 := by rw [b.sum_repr (1 : HC)]
                _ = b i := mul_one _
  have hprod_c1 : ∀ i : Fin N,
      bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (c • 1) 0 0 = c • b i := by
    intro i
    rw [bulkProdOrd_smul_right Y b (fun t => decide (deg t % 2 = 1)) B cor hIn
      (b i) (decide (deg i % 2 = 1)) c (1 : HC) 0 0, hone i]
  simp_rw [hprod_c1]
  have hsum_basis : ∀ z : HC,
      (∑ i : Fin N, (b.repr z i) • (c • b i)) = c • z := by
    intro z
    calc ∑ i : Fin N, (b.repr z i) • (c • b i)
        = ∑ i : Fin N, (c * (b.repr z i)) • b i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, mul_comm]
      _ = c • ∑ i : Fin N, (b.repr z i) • b i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]
      _ = c • z := by rw [b.sum_repr z]
  have hz : divisorLetterFamily η 0 τ l m = η l • τ l m := by
    rw [divisorLetterFamily_def]
    simp
  have hfin := hsum_basis (divisorLetterFamily η 0 τ l m)
  rw [hz] at hfin
  rw [hz]
  exact hfin

end HodgeAtoms


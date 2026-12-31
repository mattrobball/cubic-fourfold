module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_words
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_ring
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_sum

public section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

section

variable {L J I D V : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I] [Fintype I]
    [AddCommMonoid D] [AddCommGroup V] [Module ℂ V]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c₀ : J →₀ ℕ) (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ)
    (w : ℕ → I → L × (J →₀ ℕ) → ℂ)

local notation "ℓ" => bulkLift θ A hA c₀
local notation "𝒳" => bulkClassMonomial θ A hA c₀ e χ x

/-- The sum of the products of `w` and the monomials in `x` with values `S`, as a finite sum ordered
by loop degree, class and degree of the monomial. -/
theorem bulkGroupedSum_eq (S : I → D × (I →₀ ℕ) → ℕ → V)
    (he : ∀ d, (e d, 0) ∈ A) (hfib : ∀ l : L, {d | e d = l}.Finite)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hx0 : ∀ i, x i 0 = 0)
    (hw : ∀ k t s, (s.1, s.2 + 1 • c₀) ∉ A → w k t s = 0)
    (hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    ∃ (K₀ : ℕ) (Δ₀ : Finset D) (n₀ : ℕ), ∀ (K : ℕ) (Δ : Finset D) (n : ℕ), K₀ ≤ K → Δ₀ ⊆ Δ →
      n₀ ≤ n →
      ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) =
        ∑ k ∈ Finset.range K, ∑ d ∈ Δ, ∑ r ∈ Finset.range n, if z ≤ (k : ℤ) then
          ∑ t, ∑ P ∈ bulkMonomials I r, (ℓ 1 (w k t) * 𝒳 (d, P)).coeff ((l, 1), m) •
            S t (d, P) ((k : ℤ) - z).toNat else 0 := by
  obtain ⟨Φ, hΦ⟩ := bulkClassMonomial_mul_finite θ A hA c₀ e χ hfib x hx0
    ((l, 1), m)
  obtain ⟨M, hM⟩ := TwistSeries.eventually_mul (fun k t => ℓ 1 (w k t)) (fun s => by
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    rw [bulkLift_coeff, hM k hk t, ite_self]) ((l, 1), m)
  refine ⟨M, Φ.image Prod.fst, (Φ.sup fun p => p.2.toMultiset.toList.length) + 1,
    fun K Δ n hK hΔ hn => ?_⟩
  let T : Finset (D × (I →₀ ℕ)) := Δ ×ˢ (Finset.range n).biUnion (bulkMonomials I)
  have hT : ∀ p ∈ Φ, p ∈ T := by
    intro p hp
    refine Finset.mem_product.mpr ⟨hΔ (Finset.mem_image_of_mem _ hp), Finset.mem_biUnion.mpr
      ⟨p.2.toMultiset.toList.length, Finset.mem_range.mpr ?_, (mem_bulkMonomials _ _).mpr rfl⟩⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p : D × (I →₀ ℕ) => p.2.toMultiset.toList.length) hp)) hn
  let g : ℕ → I → D × (I →₀ ℕ) → V := fun k t p => if z ≤ (k : ℤ) then
    (ℓ 1 (w k t) * 𝒳 p).coeff ((l, 1), m) • S t p ((k : ℤ) - z).toNat else 0
  have h1 : ∀ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
      (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 ::
          (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
        S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) =
      g q.2.1 q.2.2.1 (q.1, q.2.2.2) := by
    intro q
    rw [bulkGrouped_coeff_shift θ A hA e χ x c₀ 1 he hx _ (fun s hs => hw _ _ s hs) q.1 q.2.2.2 l m hm]
  have hg : ∀ k t p, g k t p ≠ 0 → k < K ∧ p ∈ T := by
    intro k t p h
    have h2 : (ℓ 1 (w k t) * 𝒳 p).coeff ((l, 1), m) ≠ 0 := fun h2 => h (by
      show (if z ≤ (k : ℤ) then (ℓ 1 (w k t) * 𝒳 p).coeff ((l, 1), m) •
        S t p ((k : ℤ) - z).toNat else 0) = 0
      rw [h2, zero_smul, ite_self])
    constructor
    · exact not_le.mp fun hk => h2 (hM k (hK.trans hk) t _)
    · refine hT p ?_
      by_contra hp
      exact h2 (hΦ p hp _)
  rw [finsum_congr h1, finsum_bulk_index (fun q => g q.2.1 q.2.2.1 (q.1, q.2.2.2)) K T
    fun d k t P h => hg k t (d, P) h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : ∀ t, ∑ᶠ p : D × (I →₀ ℕ), g k t (p.1, p.2) =
      ∑ d ∈ Δ, ∑ r ∈ Finset.range n, ∑ P ∈ bulkMonomials I r, g k t (d, P) := by
    intro t
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun p hp => Finset.mem_coe.mpr (hg k t p hp).2,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_biUnion ?_
    intro r _ r' _ hr
    refine Finset.disjoint_left.mpr fun P hP hP' => hr ?_
    exact ((mem_bulkMonomials _ _).mp hP).symm.trans ((mem_bulkMonomials _ _).mp hP')
  refine (Finset.sum_congr rfl fun t _ => h3 t).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hz : z ≤ (k : ℤ)
  · rw [if_pos hz]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun P _ => if_pos hz
  · rw [if_neg hz]
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun P _ => if_neg hz

end

section

variable {L J I I' D H : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I] [Fintype I]
    [LinearOrder I'] [Fintype I'] [AddCommMonoid D] [AddCommGroup H] [Module ℂ H]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c₀ : J →₀ ℕ) (e : D → L) (χ : D → ℂ) (b : Module.Basis I ℂ H) (b' : Module.Basis I' ℂ H)

local notation "ℓ" => bulkLift θ A hA c₀

/-- The coordinates in a second basis. -/
theorem Module.Basis.repr_change (h : H) (q : I') :
    b'.repr h q = ∑ i, b'.repr (b i) q * b.repr h i := by
  conv_lhs => rw [← b.sum_repr h]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- The lifted coordinates in a second basis. -/
theorem bulkLift_repr_change (n : ℕ) (h : L × (J →₀ ℕ) → H) (q : I') :
    ℓ n (fun s => b'.repr (h s) q) = ∑ i, b'.repr (b i) q • ℓ n (fun s => b.repr (h s) i) := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [← TwistSeries.coeffHom_apply s (∑ i, _), map_sum, bulkLift_coeff]
  by_cases hn : s.1.2 = n
  · rw [if_pos ⟨hn, hK, hg⟩, Module.Basis.repr_change b b']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TwistSeries.coeffHom_apply, TwistSeries.coeff_smul, bulkLift_coeff, if_pos ⟨hn, hK, hg⟩]
  · rw [if_neg fun h' => hn h'.1]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [TwistSeries.coeffHom_apply, TwistSeries.coeff_smul, bulkLift_coeff,
      if_neg fun h' => hn h'.1, mul_zero]

variable (ϑ : I → ℤ) (ϑ' : I' → ℤ) (odd : I → Bool) (odd' : I' → Bool)
    (hodd : ∀ i, odd i = true ↔ Odd (ϑ i)) (hodd' : ∀ i, odd' i = true ↔ Odd (ϑ' i))
    (hC : ∀ i q, b'.repr (b i) q ≠ 0 → odd i = odd' q)
    (t : L × (J →₀ ℕ) → H)
    (hpar : ∀ i s, b.repr (t s) i ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hpar' : ∀ i s, b'.repr (t s) i ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ' i)))
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (hcor : ∀ d k n, ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) (Module.Dual ℂ H),
      ∀ xs, M xs = cor d k (List.ofFn xs))

theorem bulkMonomials_zero (P : I →₀ ℕ) (hP : P ∈ bulkMonomials I 0) : P = 0 := by
  rw [mem_bulkMonomials, Multiset.length_toList, Multiset.card_eq_zero] at hP
  rw [← Finsupp.toMultiset_toFinsupp P, hP, map_zero]

theorem bulkMonomials_zero_eq : bulkMonomials I 0 = {0} := by
  ext P
  rw [Finset.mem_singleton]
  refine ⟨bulkMonomials_zero P, ?_⟩
  rintro rfl
  rw [mem_bulkMonomials, map_zero, Multiset.toList_zero, List.length_nil]

include hodd hodd' hC hpar hpar' hcor in
/-- For a fixed class, degree of monomials and loop degree, the sum over the labels and the monomials
does not depend on the homogeneous basis. -/
theorem bulkGroupedLevel_change (F : L × (J →₀ ℕ) → H) (s₀ : (L × ℕ) × (J →₀ ℕ)) (d : D) (r n : ℕ) :
    ∑ i, ∑ P ∈ bulkMonomials I r, (ℓ 1 (fun s => b.repr (F s) i) *
        bulkClassMonomial θ A hA c₀ e χ (fun i s => b.repr (t s) i) (d, P)).coeff
          s₀ • genusZeroFundamentalSolution B b odd cor (b i) (odd i) d P n =
      ∑ i, ∑ P ∈ bulkMonomials I' r, (ℓ 1 (fun s => b'.repr (F s) i) *
        bulkClassMonomial θ A hA c₀ e χ (fun i s => b'.repr (t s) i) (d, P)).coeff
          s₀ • genusZeroFundamentalSolution B b' odd' cor (b' i) (odd' i) d P n := by
  let ψ : TwistSeries (bulkTwist θ A hA c₀) →ₗ[ℂ] ℂ :=
    TwistSeries.coeffHom _ s₀ ∘ₗ LinearMap.mulLeft ℂ (bulkClass θ A hA c₀ e χ d)
  have hψ : ∀ (x : I → L × (J →₀ ℕ) → ℂ)
      (f : TwistSeries (bulkTwist θ A hA c₀)) (P : I →₀ ℕ),
      (f * bulkClassMonomial θ A hA c₀ e χ x (d, P)).coeff s₀ =
        ψ (f * superMonomial (fun i => ℓ 0 (x i)) P) := by
    intro x f P
    rw [bulkClassMonomial_def, ← mul_assoc, bulkClass_mul_comm, mul_assoc]
    exact (TwistSeries.coeffHom_apply s₀ _).symm
  have hψ' : ∀ (x : I' → L × (J →₀ ℕ) → ℂ)
      (f : TwistSeries (bulkTwist θ A hA c₀)) (P : I' →₀ ℕ),
      (f * bulkClassMonomial θ A hA c₀ e χ x (d, P)).coeff s₀ =
        ψ (f * superMonomial (fun i => ℓ 0 (x i)) P) := by
    intro x f P
    rw [bulkClassMonomial_def, ← mul_assoc, bulkClass_mul_comm, mul_assoc]
    exact (TwistSeries.coeffHom_apply s₀ _).symm
  have hb : ∀ i, b i = ∑ q, b'.repr (b i) q • b' q := fun i => (b'.sum_repr (b i)).symm
  have hu := bulkLift_repr_change θ A hA c₀ b b' 1 F
  have hx := bulkLift_repr_change θ A hA c₀ b b' 0 t
  by_cases h0 : d = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [bulkMonomials_zero_eq, bulkMonomials_zero_eq]
    simp only [Finset.sum_singleton]
    rcases n with _ | n
    · have h1 : ∀ i, (ℓ 1 (fun s => b.repr (F s) i) * bulkClassMonomial θ A hA
          c₀ e χ (fun i s => b.repr (t s) i) (0, 0)).coeff s₀ •
          genusZeroFundamentalSolution B b odd cor (b i) (odd i) (0 : D) 0 0 =
          ψ (ℓ 1 (fun s => b.repr (F s) i)) • b i := by
        intro i
        rw [genusZeroFundamentalSolution_zero, if_pos ⟨rfl, rfl⟩, hψ, superMonomial_zero, mul_one]
      have h2 : ∀ i, (ℓ 1 (fun s => b'.repr (F s) i) * bulkClassMonomial θ A hA
          c₀ e χ (fun i s => b'.repr (t s) i) (0, 0)).coeff s₀ •
          genusZeroFundamentalSolution B b' odd' cor (b' i) (odd' i) (0 : D) 0 0 =
          ψ (ℓ 1 (fun s => b'.repr (F s) i)) • b' i := by
        intro i
        rw [genusZeroFundamentalSolution_zero, if_pos ⟨rfl, rfl⟩, hψ', superMonomial_zero, mul_one]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i]
      have h3 : ∀ i, ψ (ℓ 1 (fun s => b.repr (F s) i)) • b i =
          ∑ q, (b'.repr (b i) q * ψ (ℓ 1 (fun s => b.repr (F s) i))) • b' q := by
        intro i
        conv_lhs => rw [hb i, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [smul_smul, mul_comm]
      have h4 : ∀ q, ψ (ℓ 1 (fun s => b'.repr (F s) q)) • b' q =
          ∑ i, (b'.repr (b i) q * ψ (ℓ 1 (fun s => b.repr (F s) i))) • b' q := by
        intro q
        rw [hu q, map_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_congr rfl fun q _ => h4 q,
        Finset.sum_comm]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _
        rw [genusZeroFundamentalSolution_succ, if_pos ⟨rfl, rfl⟩, smul_zero]
      · intro i _
        rw [genusZeroFundamentalSolution_succ, if_pos ⟨rfl, rfl⟩, smul_zero]
  have hne : ∀ P ∈ bulkMonomials I r, ¬ (d = 0 ∧ P = 0) := by
    rintro P hP ⟨hd, rfl⟩
    refine h0 ⟨hd, ?_⟩
    rw [mem_bulkMonomials, map_zero, Multiset.toList_zero, List.length_nil] at hP
    exact hP.symm
  have hne' : ∀ P ∈ bulkMonomials I' r, ¬ (d = 0 ∧ P = 0) := by
    rintro P hP ⟨hd, rfl⟩
    refine h0 ⟨hd, ?_⟩
    rw [mem_bulkMonomials, map_zero, Multiset.toList_zero, List.length_nil] at hP
    exact hP.symm
  rcases n with _ | n
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro i _
      refine Finset.sum_eq_zero fun P hP => ?_
      rw [genusZeroFundamentalSolution_zero, if_neg (hne' P hP), smul_zero]
    · intro i _
      refine Finset.sum_eq_zero fun P hP => ?_
      rw [genusZeroFundamentalSolution_zero, if_neg (hne P hP), smul_zero]
  have h1 : ∀ i, ∀ P ∈ bulkMonomials I r, (ℓ 1 (fun s => b.repr (F s) i) * bulkClassMonomial θ A hA
      c₀ e χ (fun i s => b.repr (t s) i) (d, P)).coeff s₀ •
      genusZeroFundamentalSolution B b odd cor (b i) (odd i) d P (n + 1) =
      B.symm (ψ (ℓ 1 (fun s => b.repr (F s) i) *
          superMonomial (fun i => ℓ 0 (fun s => b.repr (t s) i)) P) •
        (((-1 : ℂ) ^ (if odd i then P.toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd P fun w => cor d n (b i :: w.map b))) := by
    intro i P hP
    rw [genusZeroFundamentalSolution_succ, if_neg (hne P hP), hψ, map_smul, map_smul]
  have h2 : ∀ i, ∀ P ∈ bulkMonomials I' r, (ℓ 1 (fun s => b'.repr (F s) i) *
      bulkClassMonomial θ A hA
      c₀ e χ (fun i s => b'.repr (t s) i) (d, P)).coeff s₀ •
      genusZeroFundamentalSolution B b' odd' cor (b' i) (odd' i) d P (n + 1) =
      B.symm (ψ (ℓ 1 (fun s => b'.repr (F s) i) *
          superMonomial (fun i => ℓ 0 (fun s => b'.repr (t s) i)) P) •
        (((-1 : ℂ) ^ (if odd' i then P.toMultiset.toList.countP odd' else 0)) •
          descendantBulkCoefficient odd' P fun w => cor d n (b' i :: w.map b'))) := by
    intro i P hP
    rw [genusZeroFundamentalSolution_succ, if_neg (hne' P hP), hψ', map_smul, map_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (h1 i),
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (h2 i)]
  simp only [← map_sum]
  exact congrArg B.symm (superWordSum_change ϑ ϑ' (fun i => ℓ 0 (fun s => b.repr (t s) i))
    (fun i => ℓ 1 (fun s => b.repr (F s) i)) (fun i => ℓ 0 (fun s => b'.repr (t s) i))
    (fun i => ℓ 1 (fun s => b'.repr (F s) i)) odd odd' hodd hodd'
    (bulkLift_letters_comm θ A hA c₀ ϑ _ hpar) (bulkLift_letters_comm θ A hA c₀ ϑ' _ hpar')
    (fun i q => b'.repr (b i) q) hC hx hu b b' hb ψ r (cor d n) (hcor d n (r + 1)))

include hA hodd hodd' hC hpar hpar' hcor in
/-- The sum over classes, loop degrees, labels and monomials which computes a value of the ordinary
fundamental solution does not depend on the homogeneous basis. -/
theorem bulkGroupedSum_change
    (he : ∀ d, (e d, 0) ∈ A) (hfib : ∀ l : L, {d | e d = l}.Finite)
    (ht : ∀ s, s ∉ A → t s = 0) (ht0 : t 0 = 0) (v : ℕ → L × (J →₀ ℕ) → H)
    (hv : ∀ k s, (s.1, s.2 + 1 • c₀) ∉ A → v k s = 0)
    (hvfin : ∀ s, ∃ M, ∀ k, M ≤ k → v k s = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ ((fun s => b.repr (v q.2.1 s) q.2.2.1) ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i s => b.repr (t s) i) (l - e q.1, m)) •
          genusZeroFundamentalSolution B b odd cor (b q.2.2.1) (odd q.2.2.1) q.1 q.2.2.2
            ((q.2.1 : ℤ) - z).toNat else 0) =
      ∑ᶠ q : D × ℕ × I' × (I' →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ ((fun s => b'.repr (v q.2.1 s) q.2.2.1) ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i s => b'.repr (t s) i) (l - e q.1, m)) •
          genusZeroFundamentalSolution B b' odd' cor (b' q.2.2.1) (odd' q.2.2.1) q.1 q.2.2.2
            ((q.2.1 : ℤ) - z).toNat else 0) := by
  obtain ⟨K₁, Δ₁, n₁, h₁⟩ := bulkGroupedSum_eq θ A hA c₀ e χ (fun i s => b.repr (t s) i)
    (fun k i s => b.repr (v k s) i)
    (fun i p n => genusZeroFundamentalSolution B b odd cor (b i) (odd i) p.1 p.2 n) he hfib
    (fun i s hs => by rw [ht s hs, map_zero, Finsupp.zero_apply])
    (fun i => by rw [ht0, map_zero, Finsupp.zero_apply])
    (fun k i s hs => by rw [hv k s hs, map_zero, Finsupp.zero_apply])
    (fun s => (hvfin s).imp fun M hM k hk i => by rw [hM k hk, map_zero, Finsupp.zero_apply])
    l m z hm
  obtain ⟨K₂, Δ₂, n₂, h₂⟩ := bulkGroupedSum_eq θ A hA c₀ e χ (fun i s => b'.repr (t s) i)
    (fun k i s => b'.repr (v k s) i)
    (fun i p n => genusZeroFundamentalSolution B b' odd' cor (b' i) (odd' i) p.1 p.2 n) he hfib
    (fun i s hs => by rw [ht s hs, map_zero, Finsupp.zero_apply])
    (fun i => by rw [ht0, map_zero, Finsupp.zero_apply])
    (fun k i s hs => by rw [hv k s hs, map_zero, Finsupp.zero_apply])
    (fun s => (hvfin s).imp fun M hM k hk i => by rw [hM k hk, map_zero, Finsupp.zero_apply])
    l m z hm
  refine (h₁ (max K₁ K₂) (Δ₁ ∪ Δ₂) (max n₁ n₂) (le_max_left _ _) Finset.subset_union_left
    (le_max_left _ _)).trans (Eq.trans ?_ (h₂ (max K₁ K₂) (Δ₁ ∪ Δ₂) (max n₁ n₂) (le_max_right _ _)
      Finset.subset_union_right (le_max_right _ _)).symm)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun r _ => ?_
  by_cases hz : z ≤ (k : ℤ)
  · rw [if_pos hz, if_pos hz]
    exact bulkGroupedLevel_change θ A hA c₀ e χ b b' ϑ ϑ' odd odd' hodd hodd' hC t hpar hpar' B cor
      hcor (v k) ((l, 1), m) d r _
  · rw [if_neg hz, if_neg hz]

end

end HodgeAtoms

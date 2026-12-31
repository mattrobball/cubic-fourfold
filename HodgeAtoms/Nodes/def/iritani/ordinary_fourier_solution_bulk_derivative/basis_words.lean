module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

/-- A signed sum over words of a product of ring elements and a multilinear map does not change
under a change of basis which preserves parities, if the ring elements are the coordinates. -/
theorem multilinearWordSum_change {N : ℕ} {I I' R H W : Type*} [Fintype I] [Fintype I'] [Ring R]
    [Algebra ℂ R] [AddCommGroup H] [Module ℂ H] [AddCommGroup W] [Module ℂ W]
    (y : Fin N → I → R) (y' : Fin N → I' → R) (C : I → I' → ℂ)
    (hy : ∀ r q, y' r q = ∑ i, C i q • y r i) (b : I → H) (b' : I' → H)
    (hb : ∀ i, b i = ∑ q, C i q • b' q) (odd : I → Bool) (odd' : I' → Bool)
    (hC : ∀ i q, C i q ≠ 0 → odd i = odd' q) (ε : (Fin N → Bool) → ℂ) (ψ : R →ₗ[ℂ] ℂ)
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => H) W) :
    ∑ g : Fin N → I, (ε (fun r => odd (g r)) * ψ (List.ofFn fun r => y r (g r)).prod) •
        M (fun r => b (g r)) =
      ∑ g : Fin N → I', (ε (fun r => odd' (g r)) * ψ (List.ofFn fun r => y' r (g r)).prod) •
        M (fun r => b' (g r)) := by
  have hP : ∀ g' : Fin N → I', (List.ofFn fun r => y' r (g' r)).prod =
      ∑ g : Fin N → I, (∏ r, C (g r) (g' r)) • (List.ofFn fun r => y r (g r)).prod := by
    intro g'
    have h1 : (fun r => y' r (g' r)) = fun r => ∑ i, C i (g' r) • y r i :=
      funext fun r => hy r (g' r)
    rw [h1, ← MultilinearMap.mkPiAlgebraFin_apply (R := ℂ), MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
    rfl
  have hM : ∀ g : Fin N → I, M (fun r => b (g r)) =
      ∑ g' : Fin N → I', (∏ r, C (g r) (g' r)) • M (fun r => b' (g' r)) := by
    intro g
    have h1 : (fun r => b (g r)) = fun r => ∑ q, C (g r) q • b' q := funext fun r => hb (g r)
    rw [h1, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl
  have hL : ∀ g : Fin N → I, (ε (fun r => odd (g r)) * ψ (List.ofFn fun r => y r (g r)).prod) •
      M (fun r => b (g r)) = ∑ g' : Fin N → I', ((ε (fun r => odd (g r)) *
        ψ (List.ofFn fun r => y r (g r)).prod) * ∏ r, C (g r) (g' r)) • M (fun r => b' (g' r)) := by
    intro g
    rw [hM, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g' _ => smul_smul _ _ _
  have hR : ∀ g' : Fin N → I', (ε (fun r => odd' (g' r)) *
      ψ (List.ofFn fun r => y' r (g' r)).prod) • M (fun r => b' (g' r)) =
      ∑ g : Fin N → I, (ε (fun r => odd' (g' r)) * ((∏ r, C (g r) (g' r)) *
        ψ (List.ofFn fun r => y r (g r)).prod)) • M (fun r => b' (g' r)) := by
    intro g'
    rw [hP, map_sum, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun g _ => hL g, Finset.sum_congr rfl fun g' _ => hR g', Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases h0 : ∏ r, C (g r) (g' r) = 0
  · rw [h0, mul_zero, zero_mul, mul_zero]
  · have h1 : (fun r => odd (g r)) = fun r => odd' (g' r) :=
      funext fun r => hC _ _ (Finset.prod_ne_zero_iff.mp h0 r (Finset.mem_univ r))
    rw [h1]
    congr 1
    ring

section

variable {I R : Type*} [LinearOrder I] [Ring R] [Algebra ℂ R] (ϑ : I → ℤ) (x : I → R)
  (odd : I → Bool) (hodd : ∀ i, odd i = true ↔ Odd (ϑ i))

include hodd in
/-- The number of odd letters of a word before a letter. -/
theorem bulkBeforeExp_word (i : I) (w : List I) :
    bulkBeforeExp ϑ i (Multiset.toFinsupp (w : Multiset I)) =
      w.countP (fun j => odd j && decide (j < i)) := by
  induction w with
  | nil =>
    rw [Multiset.coe_nil, map_zero, bulkBeforeExp_def, Finsupp.sum_zero_index]
    rfl
  | cons k w ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      bulkBeforeExp_add, bulkBeforeExp_single_one, ih, List.countP_cons, add_comm]
    congr 1
    by_cases h1 : k < i <;> by_cases h2 : odd k = true
    · rw [if_pos ⟨h1, (hodd k).mp h2⟩, if_pos (by simp [h1, h2])]
    · rw [if_neg fun h => h2 ((hodd k).mpr h.2), if_neg (by simp [h2])]
    · rw [if_neg fun h => h1 h.1, if_neg (by simp [h1])]
    · rw [if_neg fun h => h1 h.1, if_neg (by simp [h1])]

variable (hx : ∀ i j, x i * x j = superSwapSign ϑ i j • (x j * x i))

include hodd hx in
/-- The product over a word is the monomial of the word, with the sign of its odd inversions. -/
theorem superMonomial_word (w : List I) : (w.map x).prod =
    ((-1 : ℂ) ^ monomialInversionCount odd w) • superMonomial x (Multiset.toFinsupp (w : Multiset I)) := by
  have hnil : monomialInversionCount odd ([] : List I) = 0 := by
    rw [monomialInversionCount_eq_tails]
    rfl
  have hcons : ∀ (i : I) (w : List I), monomialInversionCount odd (i :: w) =
      (if odd i then w.countP (fun j => odd j && decide (j < i)) else 0) +
        monomialInversionCount odd w := by
    intro i w
    rw [monomialInversionCount_eq_tails, List.tails_cons, List.map_cons, List.sum_cons,
      monomialInversionCount_eq_tails]
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, hnil, pow_zero, one_smul,
      Multiset.coe_nil, map_zero, superMonomial_zero]
  | cons i w ih =>
    have h1 : Multiset.toFinsupp ((i :: w : List I) : Multiset I) =
        Multiset.toFinsupp (w : Multiset I) + Finsupp.single i 1 := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
        add_comm]
    rw [List.map_cons, List.prod_cons, ih, mul_smul_comm, mul_superMonomial ϑ x hx, smul_smul,
      ← pow_add, h1, hcons i w, bulkBeforeExp_word ϑ odd hodd, add_comm]
    congr 3
    by_cases h2 : odd i = true
    · rw [if_pos ((hodd i).mp h2), if_pos h2]
    · rw [if_neg fun h => h2 ((hodd i).mpr h), if_neg h2]

include hodd hx in
/-- A normalized bulk coefficient, weighted with a linear functional of the monomial, is the sum over
the words of the monomial of the functional of the word times the evaluation of the word. -/
theorem superMonomial_smul_bulkCoefficient {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℚ W]
    [IsScalarTower ℚ ℂ W] (ψ : R →ₗ[ℂ] ℂ) (P : I →₀ ℕ) (evaluate : List I → W) :
    ψ (superMonomial x P) • descendantBulkCoefficient odd P evaluate =
      ((P.toMultiset.toList.length.factorial : ℂ)⁻¹) •
        ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
          ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) * ψ (w.map x).prod) •
            evaluate w := by
  have hw : ∀ w ∈ P.toMultiset.toList.permutations.toFinset,
      w.Perm P.toMultiset.toList ∧ Multiset.toFinsupp (w : Multiset I) = P := by
    intro w hw
    have h1 : w.Perm P.toMultiset.toList := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    refine ⟨h1, ?_⟩
    rw [Multiset.coe_eq_coe.mpr h1, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  have hq : ∀ (q : ℚ) (v : W), q • v = (q : ℂ) • v := fun q v =>
    (algebraMap_smul ℂ q v).symm.trans (by rw [eq_ratCast])
  have hc : ∀ n : ℕ, (((-1 : ℚ) ^ n : ℚ) : ℂ) = (-1 : ℂ) ^ n := fun n => by
    rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  by_cases h : ∃ i ∈ P.support, odd i = true ∧ 1 < P i
  · obtain ⟨i, -, hi, hPi⟩ := h
    have h0 : superMonomial x P = 0 := superMonomial_eq_zero ϑ x hx P i ((hodd i).mp hi) hPi
    rw [h0, map_zero, zero_smul, Finset.sum_eq_zero, smul_zero]
    intro w hw'
    rw [superMonomial_word ϑ x odd hodd hx w, (hw w hw').2, h0, smul_zero, map_zero, mul_zero,
      zero_smul]
  · rw [descendantBulkCoefficient_eq_sum_words odd P evaluate h, hq, smul_comm]
    push_cast
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw' => ?_
    obtain ⟨h1, h2⟩ := hw w hw'
    rw [hq, hc, smul_smul, superMonomial_word ϑ x odd hodd hx w, h2, map_smul, smul_eq_mul,
      h1.countP_eq odd, pow_add]
    congr 1
    ring

end

/-- The monomials of total degree `n`. -/
noncomputable def bulkMonomials (I : Type*) [Fintype I] (n : ℕ) : Finset (I →₀ ℕ) :=
  Finset.univ.image fun f : Fin n → I => Multiset.toFinsupp ((List.ofFn f : List I) : Multiset I)

theorem mem_bulkMonomials {I : Type*} [Fintype I] (n : ℕ) (P : I →₀ ℕ) :
    P ∈ bulkMonomials I n ↔ P.toMultiset.toList.length = n := by
  unfold bulkMonomials
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    rw [Multiset.length_toList, Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
  · rintro rfl
    refine Finset.mem_image.mpr ⟨P.toMultiset.toList.get, Finset.mem_univ _, ?_⟩
    rw [List.ofFn_get, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

/-- A sum over monomials of degree `n` and their words is the sum over all words of length `n`. -/
theorem sum_bulkMonomials_words {I V : Type*} [Fintype I] [DecidableEq (List I)]
    [AddCommMonoid V] (n : ℕ) (F : List I → V) :
    ∑ P ∈ bulkMonomials I n, ∑ w ∈ P.toMultiset.toList.permutations.toFinset, F w =
      ∑ f : Fin n → I, F (List.ofFn f) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := bulkMonomials I n)
    (g := fun f : Fin n → I => Multiset.toFinsupp ((List.ofFn f : List I) : Multiset I))
    fun f _ => by
      unfold bulkMonomials
      exact Finset.mem_image_of_mem _ (Finset.mem_univ f)]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [mem_bulkMonomials] at hP
  rw [← Finset.sum_image (f := F) (g := fun f : Fin n → I => List.ofFn f)
    (List.ofFn_injective.injOn)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  rw [List.mem_toFinset, List.mem_permutations, Finset.mem_image]
  constructor
  · intro hw
    have hn : w.length = n := hw.length_eq.trans hP
    subst hn
    refine ⟨w.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, List.ofFn_get w⟩
    rw [List.ofFn_get, Multiset.coe_eq_coe.mpr hw, Multiset.coe_toList,
      Finsupp.toMultiset_toFinsupp]
  · rintro ⟨f, hf, rfl⟩
    have h1 := (Finset.mem_filter.mp hf).2
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← h1, Multiset.toFinsupp_toMultiset]

section

variable {I R H W : Type*} [LinearOrder I] [Fintype I] [Ring R] [Algebra ℂ R] [AddCommGroup H]
  [Module ℂ H] [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]

/-- The sign of a word with a distinguished first letter: the reversal of its odd letters, and the
passage of the odd letters past the first letter if this is odd. -/
noncomputable def superWordSign {n : ℕ} (β : Fin (n + 1) → Bool) : ℂ :=
  (-1) ^ (if β 0 then (List.ofFn fun r : Fin n => β r.succ).countP id else 0) *
    (-1) ^ ((List.ofFn fun r : Fin n => β r.succ).countP id *
      ((List.ofFn fun r : Fin n => β r.succ).countP id - 1) / 2)

/-- The sum over the monomials of degree `n` of normalized bulk coefficients with a distinguished
first insertion, as a sum over words of length `n + 1`. -/
theorem superWordSum (ϑ : I → ℤ) (x u : I → R) (odd : I → Bool)
    (hodd : ∀ i, odd i = true ↔ Odd (ϑ i))
    (hx : ∀ i j, x i * x j = superSwapSign ϑ i j • (x j * x i)) (ψ : R →ₗ[ℂ] ℂ) (b : I → H)
    (n : ℕ) (K : List H → W) (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) W)
    (hK : ∀ v : Fin (n + 1) → H, M v = K (List.ofFn v)) :
    ∑ t, ∑ P ∈ bulkMonomials I n, ψ (u t * superMonomial x P) •
        (((-1 : ℂ) ^ (if odd t then P.toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd P fun w => K (b t :: w.map b)) =
      ((n.factorial : ℂ)⁻¹) • ∑ g : Fin (n + 1) → I, (superWordSign (fun r => odd (g r)) *
        ψ (List.ofFn fun r => (Fin.cons u (fun _ => x) : Fin (n + 1) → I → R) r (g r)).prod) •
          M (fun r => b (g r)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => I).sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∀ P ∈ bulkMonomials I n, ψ (u t * superMonomial x P) •
      (((-1 : ℂ) ^ (if odd t then P.toMultiset.toList.countP odd else 0)) •
        descendantBulkCoefficient odd P fun w => K (b t :: w.map b)) =
      ((n.factorial : ℂ)⁻¹) • ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
        ((-1 : ℂ) ^ (if odd t then w.countP odd else 0) *
          ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) * ψ (u t * (w.map x).prod))) •
            K (b t :: w.map b) := by
    intro P hP
    have h2 := superMonomial_smul_bulkCoefficient ϑ x odd hodd hx
      (ψ ∘ₗ LinearMap.mulLeft ℂ (u t)) P fun w => K (b t :: w.map b)
    rw [mem_bulkMonomials] at hP
    rw [hP] at h2
    rw [smul_comm]
    refine (congrArg _ h2).trans ?_
    rw [smul_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
    have h3 : w.Perm P.toMultiset.toList := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    rw [smul_smul, h3.countP_eq odd]
    rfl
  rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, sum_bulkMonomials_words n fun w =>
    ((-1 : ℂ) ^ (if odd t then w.countP odd else 0) *
      ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) * ψ (u t * (w.map x).prod))) •
        K (b t :: w.map b)]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  have h4 : (List.ofFn fun r : Fin n => odd (f r)).countP id = (List.ofFn f).countP odd := by
    have h := congrArg (List.countP id) (List.map_ofFn (f := f) (g := odd))
    rw [List.countP_map] at h
    exact h.symm
  have h5 : M (fun r => b ((Fin.consEquiv fun _ : Fin (n + 1) => I) (t, f) r)) =
      K (b t :: (List.ofFn f).map b) := by
    rw [hK, List.ofFn_succ, List.map_ofFn]
    rfl
  have h6 : (List.ofFn fun r => (Fin.cons u (fun _ => x) : Fin (n + 1) → I → R) r
      ((Fin.consEquiv fun _ : Fin (n + 1) => I) (t, f) r)).prod =
      u t * ((List.ofFn f).map x).prod := by
    rw [List.ofFn_succ, List.prod_cons, List.map_ofFn]
    rfl
  have h7 : superWordSign (fun r => odd ((Fin.consEquiv fun _ : Fin (n + 1) => I) (t, f) r)) =
      (-1) ^ (if odd t then (List.ofFn f).countP odd else 0) *
        (-1) ^ ((List.ofFn f).countP odd * ((List.ofFn f).countP odd - 1) / 2) := by
    rw [← h4]
    rfl
  rw [h5, h6, h7, mul_assoc]

/-- The sum over the monomials of degree `n` of normalized bulk coefficients does not depend on the
homogeneous basis. -/
theorem superWordSum_change {I' : Type*} [LinearOrder I'] [Fintype I'] (ϑ : I → ℤ) (ϑ' : I' → ℤ)
    (x u : I → R) (x' u' : I' → R) (odd : I → Bool) (odd' : I' → Bool)
    (hodd : ∀ i, odd i = true ↔ Odd (ϑ i)) (hodd' : ∀ i, odd' i = true ↔ Odd (ϑ' i))
    (hx : ∀ i j, x i * x j = superSwapSign ϑ i j • (x j * x i))
    (hx' : ∀ i j, x' i * x' j = superSwapSign ϑ' i j • (x' j * x' i))
    (C : I → I' → ℂ) (hC : ∀ i q, C i q ≠ 0 → odd i = odd' q)
    (hxC : ∀ q, x' q = ∑ i, C i q • x i) (huC : ∀ q, u' q = ∑ i, C i q • u i)
    (b : I → H) (b' : I' → H) (hb : ∀ i, b i = ∑ q, C i q • b' q)
    (ψ : R →ₗ[ℂ] ℂ) (n : ℕ) (K : List H → W)
    (hK : ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) W, ∀ v, M v = K (List.ofFn v)) :
    ∑ t, ∑ P ∈ bulkMonomials I n, ψ (u t * superMonomial x P) •
        (((-1 : ℂ) ^ (if odd t then P.toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd P fun w => K (b t :: w.map b)) =
      ∑ t, ∑ P ∈ bulkMonomials I' n, ψ (u' t * superMonomial x' P) •
        (((-1 : ℂ) ^ (if odd' t then P.toMultiset.toList.countP odd' else 0)) •
          descendantBulkCoefficient odd' P fun w => K (b' t :: w.map b')) := by
  obtain ⟨M, hM⟩ := hK
  rw [superWordSum ϑ x u odd hodd hx ψ b n K M hM, superWordSum ϑ' x' u' odd' hodd' hx' ψ b' n K M hM]
  refine congrArg _ (multilinearWordSum_change _ _ C (fun r q => ?_) b b' hb odd odd' hC
    superWordSign ψ M)
  refine Fin.cases ?_ (fun r => ?_) r
  · exact huC q
  · exact hxC q

end

end HodgeAtoms

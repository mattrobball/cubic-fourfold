module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.scalar_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public noncomputable section

open scoped Classical
open scoped BigOperators

namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

open scoped Classical in
/-- Two `z`-free elements of the common coefficient ring with coefficient families `F` and `G`
have product `x * y` whose coefficient family is the signed convolution `bulkFamilyProd theta F G`
(and the convolution sums at the family indices have finite support). -/
theorem coefficients_mul
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
    {𝓡 : AlgCat ℂ} (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
    (hR : (⟨𝓡, cf⟩ : Σ' R : AlgCat ℂ, ℕ → ℤ → M → Idx[d] → R → ℂ) =
      ⟨coneBulkCompletedAlgebra data,
        fun z k β ν x => coeffS z k (coneBulkCoefficient data β ν x)⟩)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L)
    (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    {x y : 𝓡} {F G : (L × ℤ) × (J →₀ ℕ) → ℂ}
    (hxF : ∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν x = 0)
    (hF : ∀ (β : M) (ν : Idx[d]) (k : ℤ),
      F ((val β, k), E ν) = (sgn ν : ℂ) * cf 0 k β ν x)
    (hF0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → F ((l, k), m) = 0)
    (hyG : ∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν y = 0)
    (hG : ∀ (β : M) (ν : Idx[d]) (k : ℤ),
      G ((val β, k), E ν) = (sgn ν : ℂ) * cf 0 k β ν y)
    (hG0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → G ((l, k), m) = 0) :
    (∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]),
      cf z k β ν (x * y) = 0) ∧
    (∀ (β : M) (ν : Idx[d]) (k : ℤ),
      bulkFamilyProd θ F G ((val β, k), E ν) = (sgn ν : ℂ) * cf 0 k β ν (x * y)) ∧
    (∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
      bulkFamilyProd θ F G ((l, k), m) = 0) ∧
    (∀ (β : M) (ν : Idx[d]) (k : ℤ),
      (Function.support fun p : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
        if p.1 + p.2 = ((val β, k), E ν) then
          (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * G p.2 else 0).Finite) := by
  cases hR
  dsimp only at hxF hF hG hyG ⊢
  have hθodd : ∀ n : {a : ℕ // 0 < a}, Odd (θ (e n)) ↔ Odd (d n) := fun n => by
    rw [hθ, Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_natCast]
  have hEinj : Function.Injective E := by
    intro ν ν' h
    exact enumerationExponent_injective d e (by simpa only [hE] using h)
  have hle : ∀ (ν : Idx[d]) (j : J), Odd (θ j) → E ν j ≤ 1 := by
    intro ν j hj
    obtain ⟨n, rfl⟩ := e.surjective j
    have hmem : E ν ∈ Set.range (fun ν : Idx[d] =>
        ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) := ⟨ν, (hE ν).symm⟩
    exact (mem_range_enumerationExponent_iff d e (E ν)).mp hmem n ((hθodd n).mp hj)
  have hEsurj : ∀ m : J →₀ ℕ, (∀ j, Odd (θ j) → m j ≤ 1) → m ∈ Set.range E := by
    intro m hm
    have hraw : m ∈ Set.range (fun ν : Idx[d] =>
        ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) :=
      (mem_range_enumerationExponent_iff d e m).mpr fun n hn =>
        hm (e n) ((hθodd n).mpr hn)
    rcases hraw with ⟨ν, hν⟩
    exact ⟨ν, (hE ν).trans hν⟩
  have hsgn_ne : ∀ ν : Idx[d], (sgn ν : ℂ) ≠ 0 := by
    intro ν
    rw [hsgn ν, bulkKoszulSign_pow_eq]
    exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
  have hsign_prod : ∀ (p q : (L × ℤ) × (J →₀ ℕ)),
      bulkProdSign θ p q =
        bulkKoszulSign θ ((p.2.toMultiset.sort (· ≤ ·) ++ q.2.toMultiset.sort (· ≤ ·)).get) := by
    intro p q
    rw [bulkProdSign_eq, bulkKoszulSign_sort_append]
  -- Coefficient polynomials of `x`, `y` and `x * y`.
  let c : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if l.1 ∈ Set.range val then
      if m ∈ Set.range E then Polynomial.C (F (l, m)) else 0
    else 0
  let v : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if l.1 ∈ Set.range val then
      if m ∈ Set.range E then Polynomial.C (G (l, m)) else 0
    else 0
  let out : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if h1 : l.1 ∈ Set.range val then
      if h2 : ∃ ν : Idx[d], m = E ν then
        let β := Classical.choose h1
        let ν := Classical.choose h2
        let f : ℕ →₀ ℂ := Finsupp.onFinset
          (hfinz (coneBulkCoefficient data β ν (x * y)) l.2).toFinset
          (fun z => (sgn ν : ℂ) * coeffS z l.2 (coneBulkCoefficient data β ν (x * y)))
          (fun z hz => by
            rw [Set.Finite.mem_toFinset]
            exact right_ne_zero_of_mul hz)
        (AddMonoidAlgebra.ofCoeff f : Polynomial ℂ)
      else 0
    else 0
  have hc_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (c (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν x) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : E ν ∈ Set.range E := ⟨ν, rfl⟩
    simp only [c, if_pos h1, if_pos h2]
    rw [Polynomial.coeff_C]
    by_cases hz : z = 0
    · subst hz
      simp only [if_true]
      exact hF β ν k
    · simp only [if_neg hz]
      have hx0 : coeffS z k (coneBulkCoefficient data β ν x) = 0 :=
        hxF z (Nat.pos_of_ne_zero hz) k β ν
      rw [hx0, mul_zero]
  have hv_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (v (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν y) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : E ν ∈ Set.range E := ⟨ν, rfl⟩
    simp only [v, if_pos h1, if_pos h2]
    rw [Polynomial.coeff_C]
    by_cases hz : z = 0
    · subst hz
      simp only [if_true]
      exact hG β ν k
    · simp only [if_neg hz]
      have hy0 : coeffS z k (coneBulkCoefficient data β ν y) = 0 :=
        hyG z (Nat.pos_of_ne_zero hz) k β ν
      rw [hy0, mul_zero]
  have hout_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (out (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (x * y)) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : ∃ ν' : Idx[d], E ν = E ν' := ⟨ν, rfl⟩
    simp only [out, dif_pos h1, dif_pos h2]
    have hβ' : val (Classical.choose h1) = val β := Classical.choose_spec h1
    have hν' : E ν = E (Classical.choose h2) := Classical.choose_spec h2
    have hβeq : Classical.choose h1 = β := hval hβ'
    have hνeq : Classical.choose h2 = ν := (hEinj hν').symm
    simp only [hβeq, hνeq]
    change (AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
      (hfinz (coneBulkCoefficient data β ν (x * y)) k).toFinset
      (fun z => (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (x * y)))
      (fun z hz => by
        rw [Set.Finite.mem_toFinset]
        exact right_ne_zero_of_mul hz)) : Polynomial ℂ).coeff z = _
    simp [Finsupp.onFinset_apply]
  have hc0 : ∀ l m, c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : m ∈ Set.range E
      · exact ⟨h1, h2⟩
      · exact False.elim (hne (by simp only [c, if_pos h1, if_neg h2]))
    · exact False.elim (hne (by simp only [c, if_neg h1]))
  have hv0 : ∀ l m, v l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : m ∈ Set.range E
      · exact ⟨h1, h2⟩
      · exact False.elim (hne (by simp only [v, if_pos h1, if_neg h2]))
    · exact False.elim (hne (by simp only [v, if_neg h1]))
  have ho0 : ∀ l m, out l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : ∃ ν : Idx[d], m = E ν
      · refine ⟨h1, ?_⟩
        rcases h2 with ⟨ν, rfl⟩
        exact ⟨ν, rfl⟩
      · exact False.elim (hne (by simp only [out, dif_pos h1, dif_neg h2]))
    · exact False.elim (hne (by simp only [out, dif_neg h1]))
  have hsmul_unit : ∀ (s : ℤ) (a : ℂ),
      s • (∑ _ : Unit, a • (1 : ℂ)) = (s : ℂ) * a := by
    intro s a
    simp [Fintype.sum_unique, smul_eq_mul, zsmul_eq_mul]
  have hc : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (c (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν x) :=
    fun β ν z k => hc_eq β ν k z
  have hv : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (v (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i : Unit,
          coeffS z k (coneBulkCoefficient data β ν ((fun _ : Unit => y) i)) •
            (fun _ : Unit => (1 : ℂ)) i := by
    intro β ν z k
    rw [hv_eq β ν k z, hsmul_unit]
  have ho : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (out (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i : Unit,
          coeffS z k (coneBulkCoefficient data β ν (x * (fun _ : Unit => y) i)) •
            (fun _ : Unit => (1 : ℂ)) i := by
    intro β ν z k
    rw [hout_eq β ν k z, hsmul_unit]
  have hact : FourierChamberScalarAction θ c v out :=
    coneBulk_mul_scalarAction data coeffS hS hbd val hval hvadd e θ hθodd E hE sgn hsgn
      (fun _ : Unit => (1 : ℂ)) x (fun _ : Unit => y) c v out hc hv ho hc0 hv0 ho0
  -- Coefficient identity for one term of the chamber scalar action.
  have hterm_coeff : ∀ (β : M) (ν : Idx[d]) (k : ℤ)
      (t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) (z : ℕ),
      (if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0).coeff z =
      if z = 0 then
        (if t.1 + t.2 = ((val β, k), E ν) then
          (bulkProdSign θ t.1 t.2 : ℂ) * F t.1 * G t.2 else 0)
      else 0 := by
    intro β ν k t z
    by_cases hcond : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
        (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
    · have hm1 : t.1.2 ∈ Set.range E := by
        refine hEsurj t.1.2 fun j hj => ?_
        have h : t.1.2 j ≤ E ν j := by
          rw [← hcond.2.1, Finsupp.add_apply]
          exact Nat.le_add_right _ _
        exact le_trans h (hle ν j hj)
      have hm2 : t.2.2 ∈ Set.range E := by
        refine hEsurj t.2.2 fun j hj => ?_
        have h : t.2.2 j ≤ E ν j := by
          rw [← hcond.2.1, Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact le_trans h (hle ν j hj)
      have hsum : t.1 + t.2 = ((val β, k), E ν) := by
        apply Prod.ext
        · exact hcond.1
        · exact hcond.2.1
      by_cases h1 : t.1.1.1 ∈ Set.range val
      · by_cases h2 : t.2.1.1 ∈ Set.range val
        · have hcval : c t.1.1 t.1.2 = Polynomial.C (F (t.1.1, t.1.2)) := by
            simp only [c]
            rw [if_pos h1, if_pos hm1]
          have hvval : v t.2.1 t.2.2 = Polynomial.C (G (t.2.1, t.2.2)) := by
            simp only [v]
            rw [if_pos h2, if_pos hm2]
          rw [if_pos hcond, hcval, hvval]
          rw [Algebra.algebraMap_self, Polynomial.map_id]
          have hC : Polynomial.C (F (t.1.1, t.1.2)) * Polynomial.C (G (t.2.1, t.2.2)) =
              Polynomial.C (F (t.1.1, t.1.2) * G (t.2.1, t.2.2)) := by simp
          rw [hC]
          change Polynomial.lcoeff ℂ z (bulkKoszulSign θ
              (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                  (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
              Polynomial.C (F (t.1.1, t.1.2) * G (t.2.1, t.2.2))) = _
          rw [map_zsmul, zsmul_eq_mul]
          change (bulkKoszulSign θ
              (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                  (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get : ℂ) *
              (Polynomial.C (F (t.1.1, t.1.2) * G (t.2.1, t.2.2))).coeff z = _
          rw [Polynomial.coeff_C]
          have hFeta : F (t.1.1, t.1.2) = F t.1 := rfl
          have hGeta : G (t.2.1, t.2.2) = G t.2 := rfl
          rw [hFeta, hGeta]
          by_cases hz : z = 0
          · subst hz
            simp only [if_true, if_pos hsum]
            have hsign := hsign_prod t.1 t.2
            rw [← hsign]
            ring
          · simp only [if_neg hz, mul_zero]
        · have hvzero : v t.2.1 t.2.2 = 0 := by
            simp only [v]
            rw [if_neg h2]
          have hGzero : G t.2 = 0 := by
            change G ((t.2.1.1, t.2.1.2), t.2.2) = 0
            exact hG0 t.2.1.1 t.2.1.2 t.2.2 h2
          rw [if_pos hcond, hvzero, mul_zero, smul_zero, Polynomial.coeff_zero]
          by_cases hz : z = 0
          · subst hz
            simp [if_true, if_pos hsum, hGzero]
          · simp only [if_neg hz]
      · have hczero : c t.1.1 t.1.2 = 0 := by
          simp only [c]
          rw [if_neg h1]
        have hFzero : F t.1 = 0 := by
          change F ((t.1.1.1, t.1.1.2), t.1.2) = 0
          exact hF0 t.1.1.1 t.1.1.2 t.1.2 h1
        rw [if_pos hcond, hczero, Polynomial.map_zero, zero_mul, smul_zero,
          Polynomial.coeff_zero]
        by_cases hz : z = 0
        · subst hz
          simp [if_true, if_pos hsum, hFzero]
        · simp only [if_neg hz]
    · have hsumne : t.1 + t.2 ≠ ((val β, k), E ν) := by
        intro hsum
        exact hcond ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum, hle ν⟩
      rw [if_neg hcond, Polynomial.coeff_zero]
      by_cases hz : z = 0
      · subst hz
        simp only [if_true, if_neg hsumne]
      · simp only [if_neg hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- free of `z`
    intro z hz k β ν
    let term : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → Polynomial ℂ := fun t =>
      if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0
    have hspec := fourierChamberScalarAction_spec θ c v out hact (val β, k) (E ν)
    have hfin_term : (Function.support term).Finite := by
      refine hspec.1.subset fun t ht => ?_
      rw [Function.mem_support] at ht ⊢
      intro hzero
      apply ht
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc] at hzero ⊢
        exact hzero
      · simp only [if_neg hc] at hzero ⊢
    have heq_term : out (val β, k) (E ν) = ∑ᶠ t, term t := by
      rw [hspec.2]
      refine finsum_congr fun t => ?_
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc]
      · simp only [if_neg hc]
    have houtzero : (out (val β, k) (E ν)).coeff z = 0 := by
      rw [heq_term]
      change Polynomial.lcoeff ℂ z (∑ᶠ t, term t) = 0
      have hmap : Polynomial.lcoeff ℂ z (∑ᶠ t, term t) =
          ∑ᶠ t, Polynomial.lcoeff ℂ z (term t) :=
        (Polynomial.lcoeff ℂ z).toAddMonoidHom.map_finsum hfin_term
      rw [hmap]
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      change (term t).coeff z = 0
      rw [hterm_coeff β ν k t z]
      simp [hz.ne']
    rw [hout_eq β ν k z] at houtzero
    exact (mul_eq_zero.mp houtzero).resolve_left (hsgn_ne ν)
  · -- equality at the family indices
    intro β ν k
    let term : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → Polynomial ℂ := fun t =>
      if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0
    have hspec := fourierChamberScalarAction_spec θ c v out hact (val β, k) (E ν)
    have hfin_term : (Function.support term).Finite := by
      refine hspec.1.subset fun t ht => ?_
      rw [Function.mem_support] at ht ⊢
      intro hzero
      apply ht
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc] at hzero ⊢
        exact hzero
      · simp only [if_neg hc] at hzero ⊢
    have heq_term : out (val β, k) (E ν) = ∑ᶠ t, term t := by
      rw [hspec.2]
      refine finsum_congr fun t => ?_
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc]
      · simp only [if_neg hc]
    have hcoeff0 : (out (val β, k) (E ν)).coeff 0 = ∑ᶠ t, (term t).coeff 0 := by
      rw [heq_term]
      change Polynomial.lcoeff ℂ 0 (∑ᶠ t, term t) = ∑ᶠ t, (term t).coeff 0
      have hmap : Polynomial.lcoeff ℂ 0 (∑ᶠ t, term t) =
          ∑ᶠ t, Polynomial.lcoeff ℂ 0 (term t) :=
        (Polynomial.lcoeff ℂ 0).toAddMonoidHom.map_finsum hfin_term
      rw [hmap]
      rfl
    have hsum_eq : (∑ᶠ t, (term t).coeff 0) =
        bulkFamilyProd θ F G ((val β, k), E ν) := by
      have hcongr : (∑ᶠ t, (term t).coeff 0) =
          ∑ᶠ t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)),
            (if t.1 + t.2 = ((val β, k), E ν) then
            (bulkProdSign θ t.1 t.2 : ℂ) * F t.1 * G t.2 else 0) := by
        refine finsum_congr fun t => ?_
        rw [hterm_coeff β ν k t 0]
        simp
      rw [hcongr]
      refine Eq.trans ?_ (bulkFamilyProd_def θ F G ((val β, k), E ν)).symm
      refine finsum_congr fun t => ?_
      by_cases h : t.1 + t.2 = ((val β, k), E ν)
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [← hout_eq β ν k 0, hcoeff0, hsum_eq]
  · -- vanishing at indices whose curve class is not in the image
    intro l k m hl
    rw [bulkFamilyProd_def]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases hsum : p.1 + p.2 = ((l, k), m)
    · rw [if_pos hsum]
      by_cases h1 : p.1.1.1 ∈ Set.range val
      · by_cases h2 : p.2.1.1 ∈ Set.range val
        · exfalso
          apply hl
          rcases h1 with ⟨β1, hβ1⟩
          rcases h2 with ⟨β2, hβ2⟩
          have hl' : p.1.1.1 + p.2.1.1 = l := by
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
          refine ⟨β1 + β2, ?_⟩
          rw [hvadd, hβ1, hβ2, hl']
        · have hGzero : G p.2 = 0 := by
            change G ((p.2.1.1, p.2.1.2), p.2.2) = 0
            exact hG0 p.2.1.1 p.2.1.2 p.2.2 h2
          rw [hGzero, mul_zero]
      · have hFzero : F p.1 = 0 := by
          change F ((p.1.1.1, p.1.1.2), p.1.2) = 0
          exact hF0 p.1.1.1 p.1.1.2 p.1.2 h1
        rw [hFzero, mul_zero, zero_mul]
    · rw [if_neg hsum]
  · -- finite support of the convolution sum at family indices
    intro β ν k
    let term : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → Polynomial ℂ := fun t =>
      if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0
    have hspec := fourierChamberScalarAction_spec θ c v out hact (val β, k) (E ν)
    have hfin_term : (Function.support term).Finite := by
      refine hspec.1.subset fun t ht => ?_
      rw [Function.mem_support] at ht ⊢
      intro hzero
      apply ht
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc] at hzero ⊢
        exact hzero
      · simp only [if_neg hc] at hzero ⊢
    refine hfin_term.subset fun t ht => ?_
    rw [Function.mem_support] at ht ⊢
    intro hzero
    apply ht
    have hc0 : (term t).coeff 0 = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [hterm_coeff β ν k t 0] at hc0
    simpa using hc0

section

variable {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
variable {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
variable (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
variable (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
variable (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
  (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
    coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
  coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
    coeffS q.1 a x * coeffS q.2 (k - a) y)
variable (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
variable (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
variable {𝓡 : AlgCat ℂ} (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
variable (hR : (⟨𝓡, cf⟩ : Σ' R : AlgCat ℂ, ℕ → ℤ → M → Idx[d] → R → ℂ) =
  ⟨coneBulkCompletedAlgebra data,
    fun z k β ν x => coeffS z k (coneBulkCoefficient data β ν x)⟩)
variable {L J : Type} [AddCommGroup L] [LinearOrder J]
variable (val : M → L) (hval : Function.Injective val)
variable (hvadd : ∀ x y : M, val (x + y) = val x + val y)
variable (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
variable (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
  ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
variable (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
  bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)

include hR data coeffS hS hbd hfinz hval hvadd e θ hθ hE hsgn

open scoped Classical in
/-- If `x` has the `z`-free coefficient family `F` and `y` has coefficient families `G z` at
every power of `z`, then at each power of `z` the product `x * y` has coefficient family the signed
convolution `bulkFamilyProd theta F (G z)`. -/
theorem coefficients_mul_z
    {x y : 𝓡} {F : (L × ℤ) × (J →₀ ℕ) → ℂ}
    {G : ℕ → (L × ℤ) × (J →₀ ℕ) → ℂ}
    (hxF : ∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν x = 0)
    (hF : ∀ (β : M) (ν : Idx[d]) (k : ℤ),
      F ((val β, k), E ν) = (sgn ν : ℂ) * cf 0 k β ν x)
    (hF0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → F ((l, k), m) = 0)
    (hG : ∀ (z : ℕ) (β : M) (ν : Idx[d]) (k : ℤ),
      G z ((val β, k), E ν) = (sgn ν : ℂ) * cf z k β ν y)
    (hG0 : ∀ (z : ℕ) (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
      G z ((l, k), m) = 0) :
    (∀ (z : ℕ) (β : M) (ν : Idx[d]) (k : ℤ),
      bulkFamilyProd θ F (G z) ((val β, k), E ν) =
        (sgn ν : ℂ) * cf z k β ν (x * y)) ∧
    (∀ (z : ℕ) (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
      bulkFamilyProd θ F (G z) ((l, k), m) = 0) := by
  cases hR
  dsimp only at hxF hF hG ⊢
  have hθodd : ∀ n : {a : ℕ // 0 < a}, Odd (θ (e n)) ↔ Odd (d n) := fun n => by
    rw [hθ, Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_natCast]
  have hEinj : Function.Injective E := by
    intro ν ν' h
    exact enumerationExponent_injective d e (by simpa only [hE] using h)
  have hle : ∀ (ν : Idx[d]) (j : J), Odd (θ j) → E ν j ≤ 1 := by
    intro ν j hj
    obtain ⟨n, rfl⟩ := e.surjective j
    have hmem : E ν ∈ Set.range (fun ν : Idx[d] =>
        ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) := ⟨ν, (hE ν).symm⟩
    exact (mem_range_enumerationExponent_iff d e (E ν)).mp hmem n ((hθodd n).mp hj)
  have hEsurj : ∀ m : J →₀ ℕ, (∀ j, Odd (θ j) → m j ≤ 1) → m ∈ Set.range E := by
    intro m hm
    have hraw : m ∈ Set.range (fun ν : Idx[d] =>
        ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) :=
      (mem_range_enumerationExponent_iff d e m).mpr fun n hn =>
        hm (e n) ((hθodd n).mpr hn)
    rcases hraw with ⟨ν, hν⟩
    exact ⟨ν, (hE ν).trans hν⟩
  have hsgn_ne : ∀ ν : Idx[d], (sgn ν : ℂ) ≠ 0 := by
    intro ν
    rw [hsgn ν, bulkKoszulSign_pow_eq]
    exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
  have hsign_prod : ∀ (p q : (L × ℤ) × (J →₀ ℕ)),
      bulkProdSign θ p q =
        bulkKoszulSign θ ((p.2.toMultiset.sort (· ≤ ·) ++ q.2.toMultiset.sort (· ≤ ·)).get) := by
    intro p q
    rw [bulkProdSign_eq, bulkKoszulSign_sort_append]
  let c : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if l.1 ∈ Set.range val then
      if m ∈ Set.range E then Polynomial.C (F (l, m)) else 0
    else 0
  let v : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if h1 : l.1 ∈ Set.range val then
      if h2 : ∃ ν : Idx[d], m = E ν then
        let β := Classical.choose h1
        let ν := Classical.choose h2
        let f : ℕ →₀ ℂ := Finsupp.onFinset
          (hfinz (coneBulkCoefficient data β ν y) l.2).toFinset
          (fun z => (sgn ν : ℂ) * coeffS z l.2 (coneBulkCoefficient data β ν y))
          (fun z hz => by
            rw [Set.Finite.mem_toFinset]
            exact right_ne_zero_of_mul hz)
        (AddMonoidAlgebra.ofCoeff f : Polynomial ℂ)
      else 0
    else 0
  let out : L × ℤ → (J →₀ ℕ) → Polynomial ℂ := fun l m =>
    if h1 : l.1 ∈ Set.range val then
      if h2 : ∃ ν : Idx[d], m = E ν then
        let β := Classical.choose h1
        let ν := Classical.choose h2
        let f : ℕ →₀ ℂ := Finsupp.onFinset
          (hfinz (coneBulkCoefficient data β ν (x * y)) l.2).toFinset
          (fun z => (sgn ν : ℂ) * coeffS z l.2 (coneBulkCoefficient data β ν (x * y)))
          (fun z hz => by
            rw [Set.Finite.mem_toFinset]
            exact right_ne_zero_of_mul hz)
        (AddMonoidAlgebra.ofCoeff f : Polynomial ℂ)
      else 0
    else 0
  have hc_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (c (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν x) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : E ν ∈ Set.range E := ⟨ν, rfl⟩
    simp only [c, if_pos h1, if_pos h2]
    rw [Polynomial.coeff_C]
    by_cases hz : z = 0
    · subst hz
      simp only [if_true]
      exact hF β ν k
    · simp only [if_neg hz]
      have hx0 : coeffS z k (coneBulkCoefficient data β ν x) = 0 :=
        hxF z (Nat.pos_of_ne_zero hz) k β ν
      rw [hx0, mul_zero]
  have hv_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (v (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν y) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : ∃ ν' : Idx[d], E ν = E ν' := ⟨ν, rfl⟩
    simp only [v, dif_pos h1, dif_pos h2]
    have hβ' : val (Classical.choose h1) = val β := Classical.choose_spec h1
    have hν' : E ν = E (Classical.choose h2) := Classical.choose_spec h2
    have hβeq : Classical.choose h1 = β := hval hβ'
    have hνeq : Classical.choose h2 = ν := (hEinj hν').symm
    simp only [hβeq, hνeq]
    change (AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
      (hfinz (coneBulkCoefficient data β ν y) k).toFinset
      (fun z => (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν y))
      (fun z hz => by
        rw [Set.Finite.mem_toFinset]
        exact right_ne_zero_of_mul hz)) : Polynomial ℂ).coeff z = _
    simp [Finsupp.onFinset_apply]
  have hout_eq : ∀ (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ),
      (out (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (x * y)) := by
    intro β ν k z
    have h1 : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
    have h2 : ∃ ν' : Idx[d], E ν = E ν' := ⟨ν, rfl⟩
    simp only [out, dif_pos h1, dif_pos h2]
    have hβ' : val (Classical.choose h1) = val β := Classical.choose_spec h1
    have hν' : E ν = E (Classical.choose h2) := Classical.choose_spec h2
    have hβeq : Classical.choose h1 = β := hval hβ'
    have hνeq : Classical.choose h2 = ν := (hEinj hν').symm
    simp only [hβeq, hνeq]
    change (AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
      (hfinz (coneBulkCoefficient data β ν (x * y)) k).toFinset
      (fun z => (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (x * y)))
      (fun z hz => by
        rw [Set.Finite.mem_toFinset]
        exact right_ne_zero_of_mul hz)) : Polynomial ℂ).coeff z = _
    simp [Finsupp.onFinset_apply]
  have hc0 : ∀ l m, c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : m ∈ Set.range E
      · exact ⟨h1, h2⟩
      · exact False.elim (hne (by simp only [c, if_pos h1, if_neg h2]))
    · exact False.elim (hne (by simp only [c, if_neg h1]))
  have hv0 : ∀ l m, v l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : ∃ ν : Idx[d], m = E ν
      · refine ⟨h1, ?_⟩
        rcases h2 with ⟨ν, rfl⟩
        exact ⟨ν, rfl⟩
      · exact False.elim (hne (by simp only [v, dif_pos h1, dif_neg h2]))
    · exact False.elim (hne (by simp only [v, dif_neg h1]))
  have ho0 : ∀ l m, out l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    by_cases h1 : l.1 ∈ Set.range val
    · by_cases h2 : ∃ ν : Idx[d], m = E ν
      · refine ⟨h1, ?_⟩
        rcases h2 with ⟨ν, rfl⟩
        exact ⟨ν, rfl⟩
      · exact False.elim (hne (by simp only [out, dif_pos h1, dif_neg h2]))
    · exact False.elim (hne (by simp only [out, dif_neg h1]))
  have hsmul_unit : ∀ (s : ℤ) (a : ℂ),
      s • (∑ _ : Unit, a • (1 : ℂ)) = (s : ℂ) * a := by
    intro s a
    simp [Fintype.sum_unique, smul_eq_mul, zsmul_eq_mul]
  have hc : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (c (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν x) :=
    fun β ν z k => hc_eq β ν k z
  have hv : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (v (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i : Unit,
          coeffS z k (coneBulkCoefficient data β ν ((fun _ : Unit => y) i)) •
            (fun _ : Unit => (1 : ℂ)) i := by
    intro β ν z k
    rw [hv_eq β ν k z, hsmul_unit]
  have ho : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      (out (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i : Unit,
          coeffS z k (coneBulkCoefficient data β ν (x * (fun _ : Unit => y) i)) •
            (fun _ : Unit => (1 : ℂ)) i := by
    intro β ν z k
    rw [hout_eq β ν k z, hsmul_unit]
  have hact : FourierChamberScalarAction θ c v out :=
    coneBulk_mul_scalarAction data coeffS hS hbd val hval hvadd e θ hθodd E hE sgn hsgn
      (fun _ : Unit => (1 : ℂ)) x (fun _ : Unit => y) c v out hc hv ho hc0 hv0 ho0
  have hterm_coeff : ∀ (β : M) (ν : Idx[d]) (k : ℤ)
      (t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) (z : ℕ),
      (if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0).coeff z =
      if t.1 + t.2 = ((val β, k), E ν) then
        (bulkProdSign θ t.1 t.2 : ℂ) * F t.1 * G z t.2 else 0 := by
    intro β ν k t z
    by_cases hcond : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
        (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
    · have hm1 : t.1.2 ∈ Set.range E := by
        refine hEsurj t.1.2 fun j hj => ?_
        have h : t.1.2 j ≤ E ν j := by
          rw [← hcond.2.1, Finsupp.add_apply]
          exact Nat.le_add_right _ _
        exact le_trans h (hle ν j hj)
      have hm2 : t.2.2 ∈ Set.range E := by
        refine hEsurj t.2.2 fun j hj => ?_
        have h : t.2.2 j ≤ E ν j := by
          rw [← hcond.2.1, Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact le_trans h (hle ν j hj)
      have hsum : t.1 + t.2 = ((val β, k), E ν) := by
        apply Prod.ext
        · exact hcond.1
        · exact hcond.2.1
      by_cases h1 : t.1.1.1 ∈ Set.range val
      · by_cases h2 : t.2.1.1 ∈ Set.range val
        · have hcval : c t.1.1 t.1.2 = Polynomial.C (F (t.1.1, t.1.2)) := by
            simp only [c]
            rw [if_pos h1, if_pos hm1]
          rw [if_pos hcond, hcval]
          rw [Algebra.algebraMap_self, Polynomial.map_id]
          change Polynomial.lcoeff ℂ z (bulkKoszulSign θ
              (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                  (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
              (Polynomial.C (F (t.1.1, t.1.2)) * v t.2.1 t.2.2)) = _
          rw [map_zsmul, zsmul_eq_mul]
          change (bulkKoszulSign θ
              (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                  (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get : ℂ) *
              (Polynomial.C (F (t.1.1, t.1.2)) * v t.2.1 t.2.2).coeff z = _
          rw [Polynomial.coeff_C_mul]
          have hFeta : F (t.1.1, t.1.2) = F t.1 := rfl
          rw [hFeta]
          rcases h2 with ⟨β2, hβ2⟩
          rcases hm2 with ⟨ν2, hν2⟩
          have h21 : t.2.1 = (val β2, t.2.1.2) := Prod.ext hβ2.symm rfl
          have h22 : t.2.2 = E ν2 := hν2.symm
          have hvarg : v t.2.1 t.2.2 = v (val β2, t.2.1.2) (E ν2) := by rw [h21, h22]
          rw [hvarg, hv_eq β2 ν2 t.2.1.2 z]
          rw [if_pos hsum]
          have h2eq : t.2 = ((val β2, t.2.1.2), E ν2) := Prod.ext h21 h22
          have hGz : G z t.2 =
              (sgn ν2 : ℂ) * coeffS z t.2.1.2 (coneBulkCoefficient data β2 ν2 y) := by
            rw [h2eq]
            exact hG z β2 ν2 t.2.1.2
          rw [hGz]
          have hsign := hsign_prod t.1 t.2
          rw [hsign]
          push_cast
          ring
        · have hvzero : v t.2.1 t.2.2 = 0 := by
            simp only [v, dif_neg h2]
          have hGzero : G z t.2 = 0 := by
            change G z ((t.2.1.1, t.2.1.2), t.2.2) = 0
            exact hG0 z t.2.1.1 t.2.1.2 t.2.2 h2
          rw [if_pos hcond, hvzero, mul_zero, smul_zero, Polynomial.coeff_zero]
          rw [if_pos hsum, hGzero, mul_zero]
      · have hczero : c t.1.1 t.1.2 = 0 := by
          simp only [c]
          rw [if_neg h1]
        have hFzero : F t.1 = 0 := by
          change F ((t.1.1.1, t.1.1.2), t.1.2) = 0
          exact hF0 t.1.1.1 t.1.1.2 t.1.2 h1
        rw [if_pos hcond, hczero, Polynomial.map_zero, zero_mul, smul_zero,
          Polynomial.coeff_zero]
        rw [if_pos hsum, hFzero, mul_zero, zero_mul]
    · have hsumne : t.1 + t.2 ≠ ((val β, k), E ν) := by
        intro hsum
        exact hcond ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum, hle ν⟩
      rw [if_neg hcond, Polynomial.coeff_zero, if_neg hsumne]
  refine ⟨?_, ?_⟩
  · intro z β ν k
    let term : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → Polynomial ℂ := fun t =>
      if t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1) then
        bulkKoszulSign θ
            (((Finsupp.toMultiset t.1.2).sort fun a b => a ≤ b) ++
                (Finsupp.toMultiset t.2.2).sort fun a b => a ≤ b).get •
          (Polynomial.map (algebraMap ℂ ℂ) (c t.1.1 t.1.2) * v t.2.1 t.2.2)
      else 0
    have hspec := fourierChamberScalarAction_spec θ c v out hact (val β, k) (E ν)
    have hfin_term : (Function.support term).Finite := by
      refine hspec.1.subset fun t ht => ?_
      rw [Function.mem_support] at ht ⊢
      intro hzero
      apply ht
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc] at hzero ⊢
        exact hzero
      · simp only [if_neg hc] at hzero ⊢
    have heq_term : out (val β, k) (E ν) = ∑ᶠ t, term t := by
      rw [hspec.2]
      refine finsum_congr fun t => ?_
      dsimp only [term]
      by_cases hc : t.1.1 + t.2.1 = (val β, k) ∧ t.1.2 + t.2.2 = E ν ∧
          (∀ j : J, Odd (θ j) → (E ν) j ≤ 1)
      · simp only [if_pos hc]
      · simp only [if_neg hc]
    have hcoeff : (out (val β, k) (E ν)).coeff z = ∑ᶠ t, (term t).coeff z := by
      rw [heq_term]
      change Polynomial.lcoeff ℂ z (∑ᶠ t, term t) = ∑ᶠ t, (term t).coeff z
      have hmap : Polynomial.lcoeff ℂ z (∑ᶠ t, term t) =
          ∑ᶠ t, Polynomial.lcoeff ℂ z (term t) :=
        (Polynomial.lcoeff ℂ z).toAddMonoidHom.map_finsum hfin_term
      rw [hmap]
      rfl
    have hsum : (∑ᶠ t, (term t).coeff z) =
        bulkFamilyProd θ F (G z) ((val β, k), E ν) := by
      have hcongr : (∑ᶠ t, (term t).coeff z) =
          ∑ᶠ t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)),
            (if t.1 + t.2 = ((val β, k), E ν) then
              (bulkProdSign θ t.1 t.2 : ℂ) * F t.1 * G z t.2 else 0) := by
        refine finsum_congr fun t => ?_
        rw [hterm_coeff β ν k t z]
      rw [hcongr]
      refine Eq.trans ?_ (bulkFamilyProd_def θ F (G z) ((val β, k), E ν)).symm
      refine finsum_congr fun t => ?_
      by_cases h : t.1 + t.2 = ((val β, k), E ν)
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [← hout_eq β ν k z, hcoeff, ← hsum]
  · intro z l k m hl
    rw [bulkFamilyProd_def]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases hsum : p.1 + p.2 = ((l, k), m)
    · rw [if_pos hsum]
      by_cases h1 : p.1.1.1 ∈ Set.range val
      · by_cases h2 : p.2.1.1 ∈ Set.range val
        · exfalso
          apply hl
          rcases h1 with ⟨β1, hβ1⟩
          rcases h2 with ⟨β2, hβ2⟩
          have hl' : p.1.1.1 + p.2.1.1 = l := by
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
          refine ⟨β1 + β2, ?_⟩
          rw [hvadd, hβ1, hβ2, hl']
        · have hGzero : G z p.2 = 0 := by
            change G z ((p.2.1.1, p.2.1.2), p.2.2) = 0
            exact hG0 z p.2.1.1 p.2.1.2 p.2.2 h2
          rw [hGzero, mul_zero]
      · have hFzero : F p.1 = 0 := by
          change F ((p.1.1.1, p.1.1.2), p.1.2) = 0
          exact hF0 p.1.1.1 p.1.1.2 p.1.2 h1
        rw [hFzero, mul_zero, zero_mul]
    · rw [if_neg hsum]

open scoped Classical in
/-- If the entries of a list `xs` of elements of the common coefficient ring have coefficient
families `Fs`, then the product of the list has coefficient family the iterated signed convolution
`bulkFamilyProdList theta Fs`. The unit leaf requires the unit to have the delta family. -/
theorem coefficients_prod
    (hone : ∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν (1 : 𝓡) = 0)
    (hone' : ∀ (β : M) (ν : Idx[d]) (k : ℤ),
      (if ((val β, k), E ν) = 0 then (1 : ℂ) else 0) =
        (sgn ν : ℂ) * cf 0 k β ν (1 : 𝓡)) :
    ∀ (xs : List 𝓡) (Fs : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
      List.Forall₂ (fun x F =>
        (∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν x = 0) ∧
        (∀ (β : M) (ν : Idx[d]) (k : ℤ),
          F ((val β, k), E ν) = (sgn ν : ℂ) * cf 0 k β ν x) ∧
        (∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → F ((l, k), m) = 0)) xs Fs →
      (∀ z : ℕ, 0 < z → ∀ (k : ℤ) (β : M) (ν : Idx[d]), cf z k β ν xs.prod = 0) ∧
      (∀ (β : M) (ν : Idx[d]) (k : ℤ),
        bulkFamilyProdList θ Fs ((val β, k), E ν) =
          (sgn ν : ℂ) * cf 0 k β ν xs.prod) ∧
      (∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
        bulkFamilyProdList θ Fs ((l, k), m) = 0) := by
  have hval0 : val (0 : M) = 0 := by
    have h := hvadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := val 0) (by simpa using h.symm)
  intro xs
  induction xs with
  | nil =>
    intro Fs h
    cases h with
    | nil =>
      simp only [List.prod_nil]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz k β ν
        exact hone z hz k β ν
      · intro β ν k
        rw [bulkFamilyProdList_nil]
        simpa using hone' β ν k
      · intro l k m hl
        rw [bulkFamilyProdList_nil]
        have hne : ((l, k), m) ≠ (0 : (L × ℤ) × (J →₀ ℕ)) := by
          intro h0
          apply hl
          have hl0 : l = 0 := by
            have := congrArg (fun s : (L × ℤ) × (J →₀ ℕ) => s.1.1) h0
            simpa using this
          exact ⟨0, by rw [hval0, hl0]⟩
        simp [hne]
  | cons x xs ih =>
    intro Fs h
    cases h with
    | cons hx htail =>
      rcases hx with ⟨hxF, hF, hF0⟩
      rcases ih _ htail with ⟨hxsF, hFxs, hFxs0⟩
      have hmul := coefficients_mul data coeffS hS hbd hfinz cf hR val hval hvadd e θ hθ
        E hE sgn hsgn hxF hF hF0 hxsF hFxs hFxs0
      rw [List.prod_cons, bulkFamilyProdList_cons]
      exact ⟨hmul.1, hmul.2.1, hmul.2.2.1⟩

end

end HodgeAtoms.BlowupCoefficientRings

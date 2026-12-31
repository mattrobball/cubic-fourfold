module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Hom.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.sign
import Mathlib.Data.Fintype.BigOperators

public noncomputable section

open scoped BigOperators Classical

namespace HodgeAtoms

local notation:max "fsUnit" b:arg odd:arg B:arg M:arg N:arg a:arg c:arg d:arg m:arg =>
  ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ j *
        (bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
          (List.get (Multiset.sort (Finsupp.toMultiset (Prod.fst q)) (· ≤ ·) ++
            Multiset.sort (Finsupp.toMultiset (Prod.snd q)) (· ≤ ·))) : ℂ) *
        ∑ t, Module.Basis.repr b (M a (Prod.fst p) (Prod.fst q) j) t *
          (-1 : ℂ) ^ ((ite (odd t = true) (1 : ℕ) 0) *
            Multiset.countP (fun i => odd i = true)
              (Finsupp.toMultiset (Prod.snd q))) *
          B (b t) (M c (Prod.snd p) (Prod.snd q) (N - j))

/-- The `List.countP` of the underlying list of `q.toMultiset` agrees with
`Multiset.countP` on `q.toMultiset`. -/
theorem toMultiset_toList_countP_eq {I : Type*} (odd : I → Bool) (q : I →₀ ℕ) :
    q.toMultiset.toList.countP odd = q.toMultiset.countP (fun i => odd i = true) := by
  have h := Multiset.coe_countP (fun i => odd i = true) q.toMultiset.toList
  rw [Multiset.coe_toList] at h
  exact h.symm

/-- Pushing a monomial forward along a map `f : J → I` pulls the odd-letter count back along `f`. -/
theorem toMultiset_countP_mapDomain {I J : Type*} (f : J → I) (odd : I → Bool) (q : J →₀ ℕ) :
    (q.mapDomain f).toMultiset.countP (fun i => odd i = true) =
      q.toMultiset.countP (fun j => odd (f j) = true) := by
  rw [← Finsupp.toMultiset_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter]

/-- An order isomorphism preserves the Koszul sorting sign of two concatenated bulk monomials. -/
theorem bulkKoszulSign_mapDomain_orderIso {I J : Type*} [LinearOrder I] [LinearOrder J]
    (e : J ≃o I) (odd : I → Bool) (q r : J →₀ ℕ) :
    bulkKoszulSign (fun i => if odd i = true then (1 : ℤ) else 0)
      (((q.mapDomain e).toMultiset.sort (· ≤ ·) ++
        (r.mapDomain e).toMultiset.sort (· ≤ ·)).get) =
    bulkKoszulSign (fun j => if odd (e j) = true then (1 : ℤ) else 0)
      ((q.toMultiset.sort (· ≤ ·) ++ r.toMultiset.sort (· ≤ ·)).get) := by
  classical
  rw [bulkQDETRRCrossSign, bulkQDETRRCrossSign]
  congr 1
  rw [Finsupp.sum_mapDomain_index_inj e.injective]
  apply Finsupp.sum_congr
  intro j _
  congr 1
  rw [Finsupp.sum_mapDomain_index_inj e.injective]
  apply Finsupp.sum_congr
  intro k _
  simp only [e.lt_iff_lt]

/-- Transport of `genusZeroFundamentalSolution` along an order isomorphism of bulk index types
for squarefree odd bulk monomials. -/
theorem genusZeroFundamentalSolution_mapDomain_orderIso
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I] [LinearOrder J]
    (e : J ≃o I)
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (x : H) (xOdd : Bool) (d : D) (m : J →₀ ℕ)
    (hm : ∀ j, odd (e j) = true → m j ≤ 1) (k : ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator x xOdd d (m.mapDomain e) k =
      genusZeroFundamentalSolution pairing (insertion ∘ e) (odd ∘ e) correlator x xOdd d m k := by
  have hmap0 : m.mapDomain e = 0 ↔ m = 0 := by
    constructor
    · intro h
      apply Finsupp.mapDomain_injective e.injective
      rw [h, Finsupp.mapDomain_zero]
    · rintro rfl
      exact Finsupp.mapDomain_zero
  cases k with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    by_cases hdm : d = 0 ∧ m = 0
    · have hdm' : d = 0 ∧ m.mapDomain e = 0 := ⟨hdm.1, hmap0.mpr hdm.2⟩
      rw [ite_eq_left hdm', ite_eq_left hdm]
    · have hdm' : ¬(d = 0 ∧ m.mapDomain e = 0) := fun h => hdm ⟨h.1, hmap0.mp h.2⟩
      rw [ite_eq_right hdm', ite_eq_right hdm]
  | succ k' =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    by_cases hdm : d = 0 ∧ m = 0
    · have hdm' : d = 0 ∧ m.mapDomain e = 0 := ⟨hdm.1, hmap0.mpr hdm.2⟩
      rw [ite_eq_left hdm', ite_eq_left hdm]
    · have hdm' : ¬(d = 0 ∧ m.mapDomain e = 0) := fun h => hdm ⟨h.1, hmap0.mp h.2⟩
      rw [ite_eq_right hdm', ite_eq_right hdm]
      have hcnt : (m.mapDomain e).toMultiset.toList.countP odd =
          m.toMultiset.toList.countP (odd ∘ e) := by
        rw [toMultiset_toList_countP_eq, toMultiset_toList_countP_eq,
          toMultiset_countP_mapDomain]
        rfl
      rw [hcnt]
      have hinv : ∀ w : List J,
          monomialInversionCount odd (w.map e) =
            monomialInversionCount (fun j => odd (e j)) w := by
        intro w
        rw [monomialInversionCount_eq_tails, monomialInversionCount_eq_tails]
        induction w with
        | nil => simp
        | cons a xs ih =>
          simp only [List.map_cons, List.tails_cons, List.sum_cons, ih]
          congr 1
          by_cases ha : odd (e a) = true
          · rw [ite_eq_left ha, ite_eq_left ha]
            rw [List.countP_map]
            congr 1
            funext y
            simp only [Function.comp_apply, e.lt_iff_lt]
          · simp [ha]
      have hmod : monomialDiscordanceSum e.toEquiv odd m.toMultiset.sort ≡ 0 [MOD 2] := by
        have h1 : monomialInversionCount odd (m.toMultiset.sort.map e) ≡
            monomialInversionCount (fun j => odd (e j)) m.toMultiset.sort +
              monomialDiscordanceSum e.toEquiv odd m.toMultiset.sort [MOD 2] :=
          monomialInversionCount_map_modEq e.toEquiv odd m.toMultiset.sort
        rw [hinv (m.toMultiset.sort (fun a b => a ≤ b))] at h1
        unfold Nat.ModEq at h1 ⊢
        omega
      have hpow : (-1 : ℚ) ^ monomialDiscordanceSum e.toEquiv odd m.toMultiset.sort = 1 := by
        rw [negOnePow_eq_of_modEq hmod, pow_zero]
      have hdbc := descendantBulkCoefficient_mapDomain_equiv e.toEquiv odd m hm
        (fun w => correlator d k' (x :: w.map (insertion ∘ e)))
        (fun w => correlator d k' (x :: w.map insertion))
        (fun w => by simp [List.map_map])
      rw [hpow, one_smul] at hdbc
      have hdbc' :
          descendantBulkCoefficient odd (m.mapDomain e)
            (fun word => correlator d k' (x :: word.map insertion)) =
          descendantBulkCoefficient (odd ∘ e) m
            (fun word => correlator d k' (x :: word.map (insertion ∘ e))) := hdbc
      rw [hdbc']

/-- Reindexing the ordinary fundamental-solution unitarity sum along an order isomorphism
`e : J ≃o I` transforms it into `fsUnit` on the reindexed basis and pushed-back bulk monomial. -/
theorem fsUnit_reindex_orderIso
    {I J D H : Type*} [Fintype I] [LinearOrder I] [DecidableEq I]
    [Fintype J] [LinearOrder J] [DecidableEq J]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [DecidableEq D]
    [AddCommGroup H] [Module ℂ H]
    (e : J ≃o I)
    (basis : Module.Basis I ℂ H) (deg : I → ℕ)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
    (cor : D → ℕ → List H → Module.Dual ℂ H)
    (a b : I) (d : D) (m : I →₀ ℕ)
    (hm : ∀ i, decide (deg i % 2 = 1) = true → m i ≤ 1) (N : ℕ) :
    let oddI (i : I) := decide (deg i % 2 = 1)
    let oddJ (j : J) := decide (deg (e j) % 2 = 1)
    let basisJ : Module.Basis J ℂ H := basis.reindex e.symm.toEquiv
    (∑ p ∈ Finset.antidiagonal d,
     ∑ q ∈ Finset.antidiagonal m,
     ∑ j₁ ∈ Finset.range (N + 1),
       let c₁ := genusZeroFundamentalSolution B (fun i => basis i) oddI cor
         (basis a) (oddI a) p.1 q.1 j₁
       let c₂ := genusZeroFundamentalSolution B (fun i => basis i) oddI cor
         (basis b) (oddI b) p.2 q.2 (N - j₁)
       let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
       let mulSign : ℤ := bulkKoszulSign (fun i => if oddI i then 1 else 0) word.get
       let oddCount₂ := q.2.toMultiset.toList.countP oddI
       (-1 : ℂ) ^ j₁ * (mulSign : ℂ) *
         ∑ t : I, (basis.repr c₁ t) *
           (-1 : ℂ) ^ ((deg t % 2) * oddCount₂) *
           B (basis t) c₂) =
      fsUnit basisJ oddJ B.toLinearMap
        (fun idx d' m' k =>
          genusZeroFundamentalSolution B (fun j => basisJ j) oddJ cor
            (basisJ idx) (oddJ idx) d' m' k)
        N (e.symm a) (e.symm b) d (m.mapDomain e.symm) := by
  intro oddI oddJ basisJ
  have hmap_symm : ∀ q : I →₀ ℕ, (q.mapDomain e.symm).mapDomain e = q := by
    intro q
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑e ∘ ⇑e.symm) = id := funext (fun i => e.apply_symm_apply i)
    rw [hcomp, Finsupp.mapDomain_id]
  have hsymm_map : ∀ q' : J →₀ ℕ, (q'.mapDomain e).mapDomain e.symm = q' := by
    intro q'
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑e.symm ∘ ⇑e) = id := funext (fun j => e.symm_apply_apply j)
    rw [hcomp, Finsupp.mapDomain_id]
  have hbasisJ : ∀ j : J, basisJ j = basis (e j) := fun j => by
    simp [basisJ, Module.Basis.reindex_apply]
  have hbasisJ_fun : (fun j => basisJ j) = (fun i => basis i) ∘ e :=
    funext hbasisJ
  have hoddJ_fun : oddJ = oddI ∘ e := rfl
  have hmod_par : ∀ i : I, deg i % 2 = if oddI i = true then 1 else 0 := by
    intro i
    dsimp only [oddI]
    rcases Nat.mod_two_eq_zero_or_one (deg i) with h | h <;> simp [h]
  apply Finset.sum_congr rfl
  intro p _
  refine Finset.sum_bij'
    (fun q _ => (q.1.mapDomain e.symm, q.2.mapDomain e.symm))
    (fun q' _ => (q'.1.mapDomain e, q'.2.mapDomain e))
    (fun q hq => by
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      rw [← Finsupp.mapDomain_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hq])
    (fun q' hq' => by
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      rw [← Finsupp.mapDomain_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hq', hmap_symm])
    (fun q _ => Prod.ext (hmap_symm q.1) (hmap_symm q.2))
    (fun q' _ => Prod.ext (hsymm_map q'.1) (hsymm_map q'.2))
    ?_
  · intro q hq
    have hqsum : q.1 + q.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hq1_sq : ∀ j : J, oddI (e j) = true → (q.1.mapDomain e.symm) j ≤ 1 := by
      intro j hj
      rw [show j = e.symm (e j) from (e.symm_apply_apply j).symm,
        Finsupp.mapDomain_apply_of_injective e.symm.injective]
      have hle : q.1 (e j) ≤ m (e j) := by
        rw [← hqsum, Finsupp.add_apply]
        exact Nat.le_add_right _ _
      exact le_trans hle (hm (e j) hj)
    have hq2_sq : ∀ j : J, oddI (e j) = true → (q.2.mapDomain e.symm) j ≤ 1 := by
      intro j hj
      rw [show j = e.symm (e j) from (e.symm_apply_apply j).symm,
        Finsupp.mapDomain_apply_of_injective e.symm.injective]
      have hle : q.2 (e j) ≤ m (e j) := by
        rw [← hqsum, Finsupp.add_apply]
        exact Nat.le_add_left _ _
      exact le_trans hle (hm (e j) hj)
    apply Finset.sum_congr rfl
    intro j₁ _
    have hc1 :
        genusZeroFundamentalSolution B (fun i => basis i) oddI cor
          (basis a) (oddI a) p.1 q.1 j₁ =
        genusZeroFundamentalSolution B (fun j => basisJ j) oddJ cor
          (basisJ (e.symm a)) (oddJ (e.symm a)) p.1 (q.1.mapDomain e.symm) j₁ := by
      have ha : basisJ (e.symm a) = basis a := by rw [hbasisJ, e.apply_symm_apply]
      have hoa : oddJ (e.symm a) = oddI a := by simp [oddJ, oddI]
      rw [ha, hoa, hbasisJ_fun, hoddJ_fun]
      conv_lhs => rw [← hmap_symm q.1]
      exact genusZeroFundamentalSolution_mapDomain_orderIso e B (fun i => basis i) oddI cor
        (basis a) (oddI a) p.1 (q.1.mapDomain e.symm) hq1_sq j₁
    have hc2 :
        genusZeroFundamentalSolution B (fun i => basis i) oddI cor
          (basis b) (oddI b) p.2 q.2 (N - j₁) =
        genusZeroFundamentalSolution B (fun j => basisJ j) oddJ cor
          (basisJ (e.symm b)) (oddJ (e.symm b)) p.2 (q.2.mapDomain e.symm) (N - j₁) := by
      have hb : basisJ (e.symm b) = basis b := by rw [hbasisJ, e.apply_symm_apply]
      have hob : oddJ (e.symm b) = oddI b := by simp [oddJ, oddI]
      rw [hb, hob, hbasisJ_fun, hoddJ_fun]
      conv_lhs => rw [← hmap_symm q.2]
      exact genusZeroFundamentalSolution_mapDomain_orderIso e B (fun i => basis i) oddI cor
        (basis b) (oddI b) p.2 (q.2.mapDomain e.symm) hq2_sq (N - j₁)
    have hsign :
        bulkKoszulSign (fun i => if oddI i then (1 : ℤ) else 0)
          (q.1.toMultiset.sort ++ q.2.toMultiset.sort).get =
        bulkKoszulSign (fun j => if oddJ j = true then (1 : ℤ) else 0)
          ((q.1.mapDomain e.symm).toMultiset.sort (· ≤ ·) ++
            (q.2.mapDomain e.symm).toMultiset.sort (· ≤ ·)).get := by
      conv_lhs => rw [← hmap_symm q.1, ← hmap_symm q.2]
      exact bulkKoszulSign_mapDomain_orderIso e oddI (q.1.mapDomain e.symm) (q.2.mapDomain e.symm)
    have hcnt2 :
        q.2.toMultiset.toList.countP oddI =
          (q.2.mapDomain e.symm).toMultiset.countP (fun j => oddJ j = true) := by
      rw [toMultiset_toList_countP_eq]
      conv_lhs => rw [← hmap_symm q.2]
      exact toMultiset_countP_mapDomain e oddI (q.2.mapDomain e.symm)
    dsimp only
    rw [hc1, hc2, hsign, hcnt2]
    congr 1
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro t _
    simp only [OrderIso.coe_toEquiv]
    have hrepr : basis.repr
        (genusZeroFundamentalSolution B (fun j => basisJ j) oddJ cor
          (basisJ (e.symm a)) (oddJ (e.symm a)) p.1 (q.1.mapDomain e.symm) j₁) (e t) =
        basisJ.repr
          (genusZeroFundamentalSolution B (fun j => basisJ j) oddJ cor
            (basisJ (e.symm a)) (oddJ (e.symm a)) p.1 (q.1.mapDomain e.symm) j₁) t := by
      simp [basisJ]
    rw [hrepr, ← hbasisJ t, hmod_par (e t)]
    rfl

end HodgeAtoms

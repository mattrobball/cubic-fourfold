module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.expand_shift
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Shifted variant: the raw tuple built from a block list with nonzero
zip product lies in the raw support (no block membership in `A` needed). -/
theorem bulkTuple_mem_support_of_prod_ne_zero_shift
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (theta j) → m j ≤ 1)
    (hfin : (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite)
    (q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ))
    (blocks : List (L × (J →₀ ℕ)))
    (hlen : blocks.length = (q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1)
    (hsum : blocks.sum = (l - exponent q.1, m))
    (hk : z ≤ (q.2.1 : ℤ)) (hchar : character q.1 ≠ 0)
    (hprod : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
        ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
          (fun F x => F x) blocks).prod ≠ 0)
    (hG : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
        (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat ≠ 0) :
    (q.1, q.2.1, q.2.2.1, blocks.headD 0,
      (q.2.2.2.toMultiset.sort (· ≤ ·)).zip blocks.tail) ∈ hfin.toFinset ∧
      bulkRawGroupIndex (q.1, q.2.1, q.2.2.1, blocks.headD 0,
        (q.2.2.2.toMultiset.sort (· ≤ ·)).zip blocks.tail) = q := by
  have hsignne : ∀ blks : List (L × (J →₀ ℕ)),
      ((bulkKoszulSign theta ((blks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) ≠ 0 := by
    intro blks
    rw [bulkKoszulSign_pow_eq, Int.cast_pow]
    exact pow_ne_zero _ (by norm_num)
  cases blocks with
  | nil =>
    exfalso
    simp only [List.length_nil] at hlen
    omega
  | cons x xs =>
    set word : List (Fin N) := q.2.2.2.toMultiset.sort (· ≤ ·) with hword
    have hxslen : xs.length = word.length := by
      have h1 := hlen
      simp only [List.length_cons] at h1
      omega
    have hmapfst : ((word.zip xs).map Prod.fst) = word := by
      apply List.ext_getElem
      · simp [List.length_map, List.length_zip, hxslen]
      · intro i hi1 hi2
        simp [List.getElem_map, List.getElem_zip]
    have hmapsnd : ((word.zip xs).map Prod.snd) = xs := by
      apply List.ext_getElem
      · simp [List.length_map, List.length_zip, hxslen]
      · intro i hi1 hi2
        simp [List.getElem_map, List.getElem_zip]
    have hzipprod : ((word.zip xs).map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod =
        (((word.map fun i => (fun x => (b.repr (τ x.1 x.2)) i)).zipWith
          (fun F x => F x) xs).prod) := by
      have h3 := bulkZipProd_eq_map_prod b τ (word.zip xs) word hmapfst
      rwa [hmapsnd] at h3
    have hrawprod : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
          ((word).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
            (fun F x => F x) (x :: xs)).prod =
        (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1 *
          ((word.zip xs).map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod := by
      simp only [List.zipWith_cons_cons, List.prod_cons, hzipprod]
    have hguard : ¬ (exponent q.1 + ((x :: xs).map Prod.fst).sum ≠ l ∨
          ((x :: xs).map Prod.snd).sum ≠ m ∨ (q.2.1 : ℤ) < z ∨
          ¬ ((word.zip xs).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (theta j) ∧ 1 < m j)) := by
      intro hg
      rcases hg with h | h | h | h | h
      · apply h
        have hfst : ((x :: xs).map Prod.fst).sum = l - exponent q.1 :=
          (congrArg Prod.fst (bulkListSum_pair (x :: xs : List (L × (J →₀ ℕ))))).symm.trans
            (congrArg Prod.fst hsum)
        rw [hfst, add_comm (exponent q.1) (l - exponent q.1)]
        exact sub_add_cancel _ _
      · apply h
        have hsnd : ((x :: xs).map Prod.snd).sum = m :=
          (congrArg Prod.snd (bulkListSum_pair (x :: xs : List (L × (J →₀ ℕ))))).symm.trans
            (congrArg Prod.snd hsum)
        exact hsnd
      · omega
      · apply h
        rw [hmapfst]
        exact Multiset.pairwise_sort _ _
      · obtain ⟨j, hj, hlt⟩ := h
        have hle := hm j hj
        omega
    have hP : (((word.zip xs).map Prod.fst : Multiset (Fin N))).toFinsupp = q.2.2.2 := by
      rw [hmapfst, hword, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    constructor
    · show (q.1, q.2.1, q.2.2.1, (x :: xs).headD 0, word.zip (x :: xs).tail) ∈ hfin.toFinset
      refine hfin.mem_toFinset.mpr (Function.mem_support.mpr ?_)
      show ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z
          (q.1, q.2.1, q.2.2.1, x, word.zip xs) ≠ 0
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [hmapsnd, if_neg hguard, hP]
      refine smul_ne_zero ?_ hG
      refine mul_ne_zero (mul_ne_zero (hsignne _) hchar) ?_
      rw [← hrawprod]
      exact hprod
    · show bulkRawGroupIndex (q.1, q.2.1, q.2.2.1, x, word.zip xs) = q
      rw [bulkRawGroupIndex_def]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hP))


/-- Shifted grouped coefficient expansion: the head family is supported on
`A` only after shifting its monomial by `e_a`, so the block lists are the
unshifts of lists of `A`-blocks summing to the shifted target. -/
theorem bulkGroupedCoeff_eq_sum_filter_shift {L J H D : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] {I : Type*} [LinearOrder I]
    (theta : J → ℤ) (exponent : D → L) (b : Module.Basis I ℂ H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (c₀ : J →₀ ℕ) (hvshift : ∀ l m, (l, m + c₀) ∉ A → v l m = 0)
    (d : D) (k : ℕ) (t : I) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) :
    bulkGroupedCoeff theta exponent b τ v d k t P l m =
      ∑ blocks ∈ ((bulkAList_finite A hAfinite ((P.toMultiset.sort (· ≤ ·)).length + 1)
          (l - exponent d, m + c₀)).toFinset.image
        (fun blocks => ((blocks.headD 0).1, (blocks.headD 0).2 - c₀) ::
          blocks.tail)).filter
        (fun blocks => bulkExpandSummand theta
          ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
            ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
          (l - exponent d, m) blocks ≠ 0),
        bulkExpandSummand theta
          ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
            ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
          (l - exponent d, m) blocks := by
  have hFslen : ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
      ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length =
      (P.toMultiset.sort (· ≤ ·)).length + 1 := by simp
  have hhead : ∀ x : L × (J →₀ ℕ), (x.1, x.2 + c₀) ∉ A →
      (fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) x = 0 := by
    intro x hx
    simp [hvshift x.1 x.2 hx]
  have htail : ∀ G ∈ ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)),
      ∀ x, x ∉ A → G x = 0 := by
    intro G hG x hx
    simp only [List.mem_map] at hG
    obtain ⟨i, -, rfl⟩ := hG
    simp [hτsupp x.1 x.2 hx]
  rw [bulkGroupedCoeff_def, bulkFamilyProdList_expand_head_shifted theta A hAfinite c₀ _ hhead _ htail
    (l - exponent d, m)]
  simp only [← bulkExpandSummand_def]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro blocks hblocks
  rw [Function.mem_support] at hblocks
  by_cases hcond : blocks.length =
        ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
          ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length ∧
      blocks.sum = (l - exponent d, m)
  · cases blocks with
    | nil =>
      exfalso
      simp only [List.length_nil] at hcond
      omega
    | cons x0 xs =>
      have hblocks' : bulkExpandSummand theta
          ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
            ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
          (l - exponent d, m) (x0 :: xs) ≠ 0 := hblocks
      rw [bulkExpandSummand_def, if_pos hcond] at hblocks'
      have hprod0 : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
          ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
            (fun F x => F x) (x0 :: xs)).prod ≠ 0 :=
        fun h0 => hblocks' (by rw [h0, mul_zero])
      have hzipprod : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
            ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
          (fun F x => F x) (x0 :: xs)).prod =
          (b.repr ((v x0.1 x0.2).coeff k)) t *
            (((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)).zipWith
              (fun F x => F x) xs).prod := by
        simp only [List.zipWith_cons_cons, List.prod_cons]
      have hhead0 : (b.repr ((v x0.1 x0.2).coeff k)) t ≠ 0 := by
        intro h0
        apply hprod0
        rw [hzipprod, h0]
        simp
      have htailprod0 : (((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)).zipWith
            (fun F x => F x) xs).prod ≠ 0 := by
        intro h0
        apply hprod0
        rw [hzipprod, h0]
        simp
      have hshiftA : (x0.1, x0.2 + c₀) ∈ A := by
        by_contra hnot
        exact hhead0 (by simp [hvshift x0.1 x0.2 hnot])
      have htailA : ∀ y ∈ xs, y ∈ A := by
        refine bulkZipProd_mem_of_ne_zero A _ xs htail ?_ htailprod0
        have h1 := hcond.1
        simp only [List.length_cons, hFslen] at h1
        simp only [List.length_map]
        omega
      have hsub : (x0.2 + c₀) - c₀ = x0.2 := add_tsub_cancel_right _ _
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hblocks⟩)
      refine Finset.mem_image.mpr ⟨((x0.1, x0.2 + c₀) :: xs), ?_, ?_⟩
      · rw [(bulkAList_finite A hAfinite _ _).mem_toFinset]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_cons]
          have h1 := hcond.1
          simp only [List.length_cons, hFslen] at h1
          omega
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hshiftA
          · exact htailA y hy
        · apply Prod.ext
          · have h1 := congrArg Prod.fst hcond.2
            show x0.1 + xs.sum.1 = l - exponent d
            exact h1
          · ext j
            have hj := DFunLike.congr_fun (congrArg Prod.snd hcond.2) j
            simp only [List.sum_cons, Prod.snd_add, Finsupp.add_apply] at hj
            simp only [List.sum_cons, Prod.snd_add, Finsupp.add_apply]
            omega
      · show (((x0.1, x0.2 + c₀).1,
            ((x0.1, x0.2 + c₀).2) - c₀) :: xs) = x0 :: xs
        show ((x0.1, (x0.2 + c₀) - c₀) :: xs) = x0 :: xs
        rw [hsub]
  · rw [bulkExpandSummand_def, if_neg hcond] at hblocks
    exact absurd rfl hblocks

/-- Shifted sum-over-raw-tuples equals the shifted block expansion sum. -/
theorem bulkSum_filter_eq_expand_shift
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (c₀ : J →₀ ℕ) (hvshift : ∀ l m, (l, m + c₀) ∉ A → v l m = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (theta j) → m j ≤ 1)
    (hfin : (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite)
    (q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ))
    (hz : z ≤ (q.2.1 : ℤ)) (hchar : character q.1 ≠ 0)
    (hG : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
        (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat ≠ 0) :
    (∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
      (((bulkKoszulSign theta
          (((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).flatMap
            fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
        ((b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
          (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod))) =
      ∑ blocks ∈ ((bulkAList_finite A hAfinite ((q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1)
          (l - exponent q.1, m + c₀)).toFinset.image
        (fun blocks => ((blocks.headD 0).1, (blocks.headD 0).2 - c₀) ::
          blocks.tail)).filter
        (fun blocks => bulkExpandSummand theta
          ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
            ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
          (l - exponent q.1, m) blocks ≠ 0),
        bulkExpandSummand theta
          ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
            ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
          (l - exponent q.1, m) blocks := by
  set word : List (Fin N) := q.2.2.2.toMultiset.sort (· ≤ ·) with hword
  set Fs : List ((L × (J →₀ ℕ)) → ℂ) := ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
    (word.map fun i => (fun x => (b.repr (τ x.1 x.2)) i))) with hFs
  have hFslen : Fs.length = word.length + 1 := by simp [hFs]
  have hsignne : ∀ blks : List (L × (J →₀ ℕ)),
      ((bulkKoszulSign theta ((blks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) ≠ 0 := by
    intro blks
    rw [bulkKoszulSign_pow_eq, Int.cast_pow]
    exact pow_ne_zero _ (by norm_num)
  have hsum_eq : ∀ blks : List (L × (J →₀ ℕ)),
      exponent q.1 + (blks.map Prod.fst).sum = l → (blks.map Prod.snd).sum = m →
      blks.sum = (l - exponent q.1, m) := by
    intro blks h1 h2
    rw [bulkListSum_pair]
    apply Prod.ext
    · show (blks.map Prod.fst).sum = l - exponent q.1
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1
    · exact h2
  have hcoeff_t : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
      bulkRawGroupIndex t = q → t ∈ hfin.toFinset →
      (b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
        (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod ≠ 0 := by
    intro t hπ htmem
    have htne : ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t ≠ 0 :=
      Function.mem_support.mp (hfin.mem_toFinset.mp htmem)
    have hraw := bulkRawTerm_eq_of_mem_support Y theta exponent character τ v B cor b deg l m z
      hfin q t hπ htmem
    have hscal : (((bulkKoszulSign theta
        (((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).flatMap
          fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) * character q.1 *
        ((b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
          (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod)) ≠ 0 :=
      fun h0 => htne (by rw [hraw, h0]; simp)
    exact (mul_ne_zero_iff.mp hscal).2
  have hexpand_t : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
      bulkRawGroupIndex t = q → t ∈ hfin.toFinset →
      bulkExpandSummand theta Fs (l - exponent q.1, m)
          (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd) =
        (((bulkKoszulSign theta
            (((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).flatMap
              fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          ((b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
            (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod)) := by
    intro t hπ htmem
    obtain ⟨hsuml, hsumm, hkge, hpair, hlabels, ht1, ht2, ht3, htP⟩ :=
      bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t hπ htmem
    have hlabels' : t.2.2.2.2.map Prod.fst = word := hlabels.trans hword.symm
    have hlen : (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).length = Fs.length := by
      have h1 : t.2.2.2.2.length = word.length := by
        have h2 : (t.2.2.2.2.map Prod.fst).length = word.length := by rw [hlabels']
        rwa [List.length_map] at h2
      simp only [List.length_cons, List.length_map, hFslen, h1]
    have hcond : (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).length = Fs.length ∧
        (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).sum = (l - exponent q.1, m) :=
      ⟨hlen, hsum_eq _ hsuml hsumm⟩
    rw [bulkExpandSummand_def, if_pos hcond]
    congr 1
    have hzipprod : (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod =
        (((word.map fun i => (fun x => (b.repr (τ x.1 x.2)) i)).zipWith
          (fun F x => F x) (t.2.2.2.2.map Prod.snd)).prod) :=
      bulkZipProd_eq_map_prod b τ t.2.2.2.2 word hlabels'
    rw [hFs]
    simp only [List.zipWith_cons_cons, List.prod_cons, ← hzipprod]
  have hblocksA : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
      bulkRawGroupIndex t = q → t ∈ hfin.toFinset →
      (∀ y ∈ ((t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
        t.2.2.2.2.map Prod.snd), y ∈ A) ∧
      ((t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
        t.2.2.2.2.map Prod.snd).length = word.length + 1 ∧
      ((t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
        t.2.2.2.2.map Prod.snd).sum = (l - exponent q.1, m + c₀) := by
    intro t hπ htmem
    obtain ⟨hsuml, hsumm, hkge, hpair, hlabels, ht1, ht2, ht3, htP⟩ :=
      bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t hπ htmem
    have hlabels' : t.2.2.2.2.map Prod.fst = word := hlabels.trans hword.symm
    have hlen : (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).length = word.length + 1 := by
      have h1 : t.2.2.2.2.length = word.length := by
        have h2 : (t.2.2.2.2.map Prod.fst).length = word.length := by rw [hlabels']
        rwa [List.length_map] at h2
      simp only [List.length_cons, List.length_map, h1]
    have hsumshift : ((t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
        t.2.2.2.2.map Prod.snd).sum = (l - exponent q.1, m + c₀) := by
      have hsumblocks := hsum_eq _ hsuml hsumm
      apply Prod.ext
      · have h1 := congrArg Prod.fst hsumblocks
        show (t.2.2.2.1.1, t.2.2.2.1.2 + c₀).1 +
          (t.2.2.2.2.map Prod.snd).sum.1 = l - exponent q.1
        exact h1
      · ext j
        have hj := DFunLike.congr_fun (congrArg Prod.snd hsumblocks) j
        simp only [List.sum_cons, Prod.snd_add, Finsupp.add_apply] at hj
        simp only [Prod.snd_add, Finsupp.add_apply]
        first | omega | (simp; omega)
    refine ⟨?_, hlen, hsumshift⟩
    intro y hy
    have hcoeff0 := hcoeff_t t hπ htmem
    obtain ⟨hv0, hτprod0⟩ := mul_ne_zero_iff.mp hcoeff0
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨factor, hfactor, rfl⟩
    · by_contra hnot
      exact hv0 (by simp [hvshift t.2.2.2.1.1 t.2.2.2.1.2 hnot])
    · have hterm0 : (b.repr (τ factor.2.1 factor.2.2)) factor.1 ≠ 0 := by
        intro h0eq
        apply hτprod0
        exact List.prod_eq_zero (h0eq ▸ List.mem_map.mpr ⟨factor, hfactor, rfl⟩)
      by_contra hnot
      exact hterm0 (by simp [hτsupp factor.2.1 factor.2.2 hnot])
  refine Finset.sum_bij' (fun t _ => t.2.2.2.1 :: t.2.2.2.2.map Prod.snd)
    (fun blks _ => (q.1, q.2.1, q.2.2.1, blks.headD 0, word.zip blks.tail)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmemA, hlen, hsum⟩ := hblocksA t htπ htsupp
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr
        ⟨((t.2.2.2.1.1, t.2.2.2.1.2 + c₀) :: t.2.2.2.2.map Prod.snd), ?_, ?_⟩
      · rw [(bulkAList_finite A hAfinite _ _).mem_toFinset]
        exact ⟨hlen, hmemA, hsum⟩
      · have hsub : (t.2.2.2.1.2 + c₀) - c₀ =
            t.2.2.2.1.2 := add_tsub_cancel_right _ _
        show (((t.2.2.2.1.1, t.2.2.2.1.2 + c₀).1,
            ((t.2.2.2.1.1, t.2.2.2.1.2 + c₀).2) -
              c₀) :: t.2.2.2.2.map Prod.snd) =
            t.2.2.2.1 :: t.2.2.2.2.map Prod.snd
        show ((t.2.2.2.1.1,
            (t.2.2.2.1.2 + c₀) - c₀) ::
            t.2.2.2.2.map Prod.snd) = t.2.2.2.1 :: t.2.2.2.2.map Prod.snd
        rw [hsub]
    · rw [hexpand_t t htπ htsupp]
      exact mul_ne_zero (hsignne _) (hcoeff_t t htπ htsupp)
  · intro blks hblks
    obtain ⟨hBq, hexpand0⟩ := Finset.mem_filter.mp hblks
    obtain ⟨shifted, hshiftmem, hblks_eq⟩ := Finset.mem_image.mp hBq
    rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hshiftmem
    obtain ⟨hlenShift, -, hsumShift⟩ := hshiftmem
    have hlen : blks.length = word.length + 1 := by
      rw [← hblks_eq]
      cases shifted with
      | nil =>
        exfalso
        simp only [List.length_nil] at hlenShift
        omega
      | cons y ys =>
        simp only [List.length_cons, List.headD_cons, List.tail_cons] at hlenShift ⊢
        omega
    have hsum : blks.sum = (l - exponent q.1, m) := by
      have hcond0 : blks.length = Fs.length ∧ blks.sum = (l - exponent q.1, m) := by
        by_contra hc
        apply hexpand0
        rw [bulkExpandSummand_def, if_neg hc]
      exact hcond0.2
    have hcond : blks.length = Fs.length ∧ blks.sum = (l - exponent q.1, m) :=
      ⟨hlen.trans hFslen.symm, hsum⟩
    have hzip0 : (Fs.zipWith (fun F x => F x) blks).prod ≠ 0 := by
      intro h0
      apply hexpand0
      rw [bulkExpandSummand_def, if_pos hcond, h0, mul_zero]
    obtain ⟨htupmem, htupπ⟩ := bulkTuple_mem_support_of_prod_ne_zero_shift Y theta exponent character A
      τ v B cor b deg l m z hm hfin q blks hlen hsum hz hchar hzip0 hG
    exact Finset.mem_filter.mpr ⟨htupmem, htupπ⟩
  · intro t ht
    obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
    obtain ⟨hsuml, hsumm, hkge, hpair, hlabels, ht1, ht2, ht3, htP⟩ :=
      bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t htπ htsupp
    have hlabels' : t.2.2.2.2.map Prod.fst = word := hlabels.trans hword.symm
    show (q.1, q.2.1, q.2.2.1, t.2.2.2.1, word.zip (t.2.2.2.2.map Prod.snd)) = t
    have hzip : word.zip (t.2.2.2.2.map Prod.snd) = t.2.2.2.2 := by
      rw [← hlabels']
      exact bulkZipMapFstSnd _
    rw [hzip]
    exact Prod.ext ht1.symm (Prod.ext ht2.symm (Prod.ext ht3.symm rfl))
  · intro blks hblks
    obtain ⟨hBq, -⟩ := Finset.mem_filter.mp hblks
    obtain ⟨shifted, hshiftmem, hblks_eq⟩ := Finset.mem_image.mp hBq
    rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hshiftmem
    obtain ⟨hlenShift, -, -⟩ := hshiftmem
    have hlen : blks.length = word.length + 1 := by
      rw [← hblks_eq]
      cases shifted with
      | nil =>
        exfalso
        simp only [List.length_nil] at hlenShift
        omega
      | cons y ys =>
        simp only [List.length_cons, List.headD_cons, List.tail_cons] at hlenShift ⊢
        omega
    cases blks with
    | nil =>
      exfalso
      simp only [List.length_nil] at hlen
      omega
    | cons x xs =>
      show x :: (word.zip xs).map Prod.snd = x :: xs
      rw [bulkZipMapSnd_take]
      have hxslen : xs.length = word.length := by
        have h1 := hlen
        simp only [List.length_cons] at h1
        omega
      rw [List.take_of_length_le (le_of_eq hxslen)]
  · intro t ht
    obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
    exact (hexpand_t t htπ htsupp).symm

/-- Grouping of the ordinary Fourier solution by primary monomial, with the
head family supported on `A` only after shifting by `e_a`. -/
theorem ordinaryFourierSolutionValue_grouped_shift
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (c₀ : J →₀ ℕ) (hvshift : ∀ l m, (l, m + c₀) ∉ A → v l m = 0)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hCoeff : ∀ l m z,
      (Function.support (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite ∧
      out l m z = ∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    out l m z =
      ∑ᶠ q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ),
        if z ≤ (q.2.1 : ℤ) then
          (character q.1 * bulkGroupedCoeff theta exponent b τ v q.1 q.2.1 q.2.2.1 q.2.2.2 l m) •
            genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
              (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat
        else 0 := by
  obtain ⟨hfin, houteq⟩ := hCoeff l m z
  set Qfin : Finset (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ)) :=
    hfin.toFinset.image bulkRawGroupIndex with hQfin
  have hfinset : (∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t) =
      ∑ t ∈ hfin.toFinset, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t :=
    finsum_eq_sum_of_support_subset _ (fun t ht => Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ht))
  have hfiber : ∑ t ∈ hfin.toFinset, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t =
      ∑ q ∈ Qfin, ∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
        ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t :=
    (Finset.sum_fiberwise_of_maps_to (s := hfin.toFinset) (t := Qfin) (g := bulkRawGroupIndex)
      (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) _).symm
  have hsuppRHS : Function.support (fun q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ) =>
        if z ≤ (q.2.1 : ℤ) then
          (character q.1 * bulkGroupedCoeff theta exponent b τ v q.1 q.2.1 q.2.2.1 q.2.2.2 l m) •
            genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
              (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat
        else 0) ⊆ ↑Qfin := by
    intro q hq
    rw [Function.mem_support] at hq
    by_cases hzq : z ≤ (q.2.1 : ℤ)
    · rw [if_pos hzq] at hq
      have hGq : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
            (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat ≠ 0 :=
        fun h0 => hq (by simp [h0])
      have hcharq : character q.1 * bulkGroupedCoeff theta exponent b τ v q.1 q.2.1 q.2.2.1 q.2.2.2 l m ≠ 0 :=
        fun h0 => hq (by simp [h0])
      have hchar0 : character q.1 ≠ 0 := (mul_ne_zero_iff.mp hcharq).1
      have hgrp0 : bulkGroupedCoeff theta exponent b τ v q.1 q.2.1 q.2.2.1 q.2.2.2 l m ≠ 0 :=
        (mul_ne_zero_iff.mp hcharq).2
      have hstep := bulkGroupedCoeff_eq_sum_filter_shift theta exponent b τ v A hAfinite hτsupp c₀ hvshift
        q.1 q.2.1 q.2.2.1 q.2.2.2 l m
      obtain ⟨blocks, hblocks2, hblocks0⟩ : ∃ blocks,
          blocks ∈ ((bulkAList_finite A hAfinite ((q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1)
              (l - exponent q.1, m + c₀)).toFinset.image
            (fun blocks => ((blocks.headD 0).1, (blocks.headD 0).2 - c₀) ::
              blocks.tail)).filter
            (fun blocks => bulkExpandSummand theta
              ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
                ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
              (l - exponent q.1, m) blocks ≠ 0) ∧
          bulkExpandSummand theta
            ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
              ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
            (l - exponent q.1, m) blocks ≠ 0 := by
        by_contra hc
        apply hgrp0
        rw [hstep]
        refine Finset.sum_eq_zero fun blocks hb => ?_
        by_contra hb0
        exact hc ⟨blocks, hb, hb0⟩
      obtain ⟨hBq, -⟩ := Finset.mem_filter.mp hblocks2
      obtain ⟨shifted, hshiftmem, hblks_eq⟩ := Finset.mem_image.mp hBq
      rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hshiftmem
      obtain ⟨hlenShift, -, hsumShift⟩ := hshiftmem
      have hlen : blocks.length = (q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1 := by
        rw [← hblks_eq]
        cases shifted with
        | nil =>
          exfalso
          simp only [List.length_nil] at hlenShift
          omega
        | cons y ys =>
          simp only [List.length_cons, List.headD_cons, List.tail_cons] at hlenShift ⊢
          omega
      have hsum : blocks.sum = (l - exponent q.1, m) := by
        have hcond0 : blocks.length =
              ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
                ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length ∧
            blocks.sum = (l - exponent q.1, m) := by
          by_contra hc
          apply hblocks0
          rw [bulkExpandSummand_def, if_neg hc]
        exact hcond0.2
      have hFslen : ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
          ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length =
          (q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1 := by simp
      have hcond : blocks.length =
            ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
              ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length ∧
          blocks.sum = (l - exponent q.1, m) := ⟨hlen.trans hFslen.symm, hsum⟩
      have hzip0 : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff q.2.1)) q.2.2.1) ::
          ((q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
            (fun F x => F x) blocks).prod ≠ 0 := by
        intro h0
        apply hblocks0
        rw [bulkExpandSummand_def, if_pos hcond, h0, mul_zero]
      obtain ⟨htupmem, htupπ⟩ := bulkTuple_mem_support_of_prod_ne_zero_shift Y theta exponent character A
        τ v B cor b deg l m z hm hfin q blocks hlen hsum hzq hchar0 hzip0 hGq
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, htupmem, htupπ⟩)
    · rw [if_neg hzq] at hq
      exact absurd rfl hq
  rw [houteq, hfinset, hfiber, finsum_eq_sum_of_support_subset _ hsuppRHS]
  refine Finset.sum_congr rfl fun q hqmem => ?_
  by_cases hzq : z ≤ (q.2.1 : ℤ)
  · rw [if_pos hzq]
    by_cases hchar0 : character q.1 = 0
    · have hinner0 : (∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
          ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
        rw [bulkRawTerm_eq_of_mem_support Y theta exponent character τ v B cor b deg l m z
          hfin q t htπ htsupp, hchar0]
        simp
      rw [hinner0, hchar0]
      simp
    · by_cases hG0 : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
          (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat = 0
      · have hinner0 : (∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
            ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
          rw [bulkRawTerm_eq_of_mem_support Y theta exponent character τ v B cor b deg l m z
            hfin q t htπ htsupp, hG0]
          simp
        rw [hinner0, hG0]
        simp
      · have hbij := (bulkSum_filter_eq_expand_shift Y theta exponent character τ v B cor b deg A
            hAfinite hτsupp c₀ hvshift l m z hm hfin q hzq hchar0 hG0).trans
          (bulkGroupedCoeff_eq_sum_filter_shift theta exponent b τ v A hAfinite hτsupp c₀ hvshift
            q.1 q.2.1 q.2.2.1 q.2.2.2 l m).symm
        have h2 : (∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
              ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t) =
            ∑ t ∈ hfin.toFinset.filter (fun t => bulkRawGroupIndex t = q),
              (character q.1 * (((bulkKoszulSign theta
                  (((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).flatMap
                    fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
                  (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod))) •
                genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
                  (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
          rw [bulkRawTerm_eq_of_mem_support Y theta exponent character τ v B cor b deg l m z
            hfin q t htπ htsupp]
          congr 1
          ring
        rw [h2, ← bulkFinsetSum_smul, ← Finset.mul_sum, hbij]
  · rw [if_neg hzq]
    refine Finset.sum_eq_zero fun t ht => ?_
    exfalso
    obtain ⟨htsupp, htπ⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, -, hkge, -, -, -, ht2, -, -⟩ :=
      bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t htπ htsupp
    rw [ht2] at hkge
    exact hzq hkge

end HodgeAtoms

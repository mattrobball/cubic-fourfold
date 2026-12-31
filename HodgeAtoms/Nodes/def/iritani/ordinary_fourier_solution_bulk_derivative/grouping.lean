module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.prodlist_expand
import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Grouped coefficient of the ordinary Fourier solution at a primary monomial `P`:
the iterated signed product of the `v`-coefficient family at loop level `k` and basis
index `t` with the `τ`-coefficient families of the sorted primary word of `P`, evaluated
at the shifted Novikov index. -/
noncomputable def bulkGroupedCoeff {L J I H D : Type*} [AddCommGroup L] [LinearOrder J]
    [LinearOrder I] [Ring H] [Module ℂ H]
    (theta : J → ℤ) (exponent : D → L) (b : Module.Basis I ℂ H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (d : D) (k : ℕ) (t : I) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) : ℂ :=
  bulkFamilyProdList theta
    ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
      ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
    (l - exponent d, m)

/-- The product of basis coefficients over a factor list whose labels are a given
word equals the zipWith product of the tau-coefficient families of that word over the
factor blocks. -/
theorem bulkZipProd_eq_map_prod {L J I H : Type*} [AddCommGroup L] [LinearOrder J]
    [LinearOrder I] [Ring H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (τ : L → (J →₀ ℕ) → H)
    (factors : List (I × (L × (J →₀ ℕ)))) (word : List I)
    (h : factors.map Prod.fst = word) :
    (factors.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod =
      (((word.map fun i => (fun x => (b.repr (τ x.1 x.2)) i)).zipWith
        (fun F x => F x) (factors.map Prod.snd)).prod) := by
  induction factors generalizing word with
  | nil =>
    have hw : word = [] := by simpa using h.symm
    subst hw
    simp
  | cons x xs ih =>
    cases word with
    | nil => simp at h
    | cons i word' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, List.zipWith_cons_cons, List.prod_cons]
      congr 1
      exact ih _ rfl

/-- A pairwise sorted list is determined by its multiset: it is the sorted word. -/
theorem bulkLabels_eq_sort {I : Type*} [LinearOrder I] (labels : List I) (P : I →₀ ℕ)
    (hpair : labels.Pairwise (· ≤ ·)) (hmul : (labels : Multiset I) = P.toMultiset) :
    labels = P.toMultiset.sort (· ≤ ·) := by
  have hperm : List.Perm labels (P.toMultiset.sort (· ≤ ·)) := by
    have h1 : (labels : Multiset I) = ((P.toMultiset.sort (· ≤ ·)) : Multiset I) := by
      rw [hmul, Multiset.sort_eq]
    exact Multiset.coe_eq_coe.mp h1
  exact List.Perm.eq_of_sortedLE hpair.sortedLE (Multiset.pairwise_sort _ _).sortedLE hperm

/-- The second component of a list sum is the sum of the second components. -/
theorem bulkListSum_snd {L J : Type*} [AddCommGroup L] [LinearOrder J] :
    ∀ l : List (L × (J →₀ ℕ)), (l.map Prod.snd).sum = l.sum.2 := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show x.2 + (xs.map Prod.snd).sum = (x + xs.sum).2
    rw [ih]
    rfl

/-- A list sum of pairs is the pair of the component sums. -/
theorem bulkListSum_pair {L J : Type*} [AddCommGroup L] [LinearOrder J] :
    ∀ l : List (L × (J →₀ ℕ)), l.sum = ((l.map Prod.fst).sum, (l.map Prod.snd).sum) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    apply Prod.ext
    · show x.1 + xs.sum.1 = x.1 + (xs.map Prod.fst).sum
      rw [ih]
    · show x.2 + xs.sum.2 = x.2 + (xs.map Prod.snd).sum
      rw [bulkListSum_snd xs]

/-- A finite sum of scalars smul is the sum of the scalar multiples. -/
theorem bulkFinsetSum_smul {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s : Finset α) (f : α → ℂ) (x : M) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_smul, ih]

/-- The grouping index of a raw summation tuple: curve class, loop level, test
index and primary monomial (the multiplicity finsupp of the factor labels). -/
noncomputable def bulkRawGroupIndex {D I L J : Type*} [LinearOrder I] [AddCommMonoid L]
    [LinearOrder J]
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    D × ℕ × I × (I →₀ ℕ) :=
  (t.1, t.2.1, t.2.2.1, ((t.2.2.2.2.map Prod.fst : List I) : Multiset I).toFinsupp)

/-- A list of pairs is the zip of its component lists. -/
theorem bulkZipMapFstSnd {α β : Type*} :
    ∀ l : List (α × β), (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a b => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The second components of a zip are the take of the second list. -/
theorem bulkZipMapSnd_take {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map Prod.snd) = l₂.take l₁.length := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp [List.zip_cons_cons, ih]

/-- The families occurring in a grouped coefficient are supported on `A`. -/
theorem bulkGroupedFam_support {L J H : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] {N : ℕ} (b : Module.Basis (Fin N) ℂ H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (k : ℕ) (t : Fin N) (P : Fin N →₀ ℕ) (F : (L × (J →₀ ℕ)) → ℂ)
    (hF : F ∈ ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
      ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))) :
    ∀ x, x ∉ A → F x = 0 := by
  intro x hx
  simp only [List.mem_cons, List.mem_map] at hF
  rcases hF with rfl | ⟨i, -, rfl⟩
  · simp [hvsupp x.1 x.2 hx]
  · simp [hτsupp x.1 x.2 hx]

/-- One summand in the block expansion of an iterated signed product. -/
noncomputable def bulkExpandSummand {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (Fs : List ((L × (J →₀ ℕ)) → ℂ)) (s : L × (J →₀ ℕ))
    (blocks : List (L × (J →₀ ℕ))) : ℂ :=
  if blocks.length = Fs.length ∧ blocks.sum = s then
    ((bulkKoszulSign theta ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
      (Fs.zipWith (fun F x => F x) blocks).prod
  else 0

/-- If the grouped block product at `q` is nonzero (with nonzero character and
fundamental solution value), the corresponding raw tuple lies in the support
of the raw term and maps to `q`. -/
theorem bulkTuple_mem_support_of_prod_ne_zero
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
    (hmem : ∀ y ∈ blocks, y ∈ A) (hsum : blocks.sum = (l - exponent q.1, m))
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
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hP))

/-- The guard conditions and component equations for a raw tuple in the
support mapping to `q`. -/
theorem bulkRawCond_of_mem_support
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
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (hfin : (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite)
    (q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ))
    (t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))))
    (hπ : bulkRawGroupIndex t = q) (hsupp : t ∈ hfin.toFinset) :
    exponent q.1 + ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum = l ∧
    ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.snd).sum = m ∧
    z ≤ (t.2.1 : ℤ) ∧ (t.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) ∧
    t.2.2.2.2.map Prod.fst = q.2.2.2.toMultiset.sort (· ≤ ·) ∧
    t.1 = q.1 ∧ t.2.1 = q.2.1 ∧ t.2.2.1 = q.2.2.1 ∧
    ((t.2.2.2.2.map Prod.fst : Multiset (Fin N))).toFinsupp = q.2.2.2 := by
  have ht1 : t.1 = q.1 := congrArg Prod.fst hπ
  have ht2 : t.2.1 = q.2.1 := congrArg (fun u => u.2.1) hπ
  have ht3 : t.2.2.1 = q.2.2.1 := congrArg (fun u => u.2.2.1) hπ
  have htP : ((t.2.2.2.2.map Prod.fst : Multiset (Fin N))).toFinsupp = q.2.2.2 :=
    congrArg (fun u => u.2.2.2) hπ
  have htne : ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t ≠ 0 :=
    Function.mem_support.mp (hfin.mem_toFinset.mp hsupp)
  have hguard : ¬ (exponent t.1 + ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum ≠ l ∨
        ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.snd).sum ≠ m ∨ (t.2.1 : ℤ) < z ∨
        ¬ (t.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (theta j) ∧ 1 < m j)) := by
    intro hg
    apply htne
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact if_pos hg
  push_neg at hguard
  obtain ⟨hsuml, hsumm, hkge, hpair, -⟩ := hguard
  rw [ht1] at hsuml
  have hmul : ((t.2.2.2.2.map Prod.fst : Multiset (Fin N))) = q.2.2.2.toMultiset := by
    have h := congrArg Finsupp.toMultiset htP
    rwa [Multiset.toFinsupp_toMultiset] at h
  exact ⟨hsuml, hsumm, hkge, hpair,
    bulkLabels_eq_sort _ _ hpair hmul, ht1, ht2, ht3, htP⟩

/-- The raw term at a support tuple mapping to `q`, in grouped form. -/
theorem bulkRawTerm_eq_of_mem_support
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
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (hfin : (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite)
    (q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ))
    (t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))))
    (hπ : bulkRawGroupIndex t = q) (hsupp : t ∈ hfin.toFinset) :
    ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t =
      (((bulkKoszulSign theta
          (((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).flatMap
            fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) * character q.1 *
        ((b.repr ((v t.2.2.2.1.1 t.2.2.2.1.2).coeff q.2.1)) q.2.2.1 *
          (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod)) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
          (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat := by
  obtain ⟨hsuml, hsumm, hkge, hpair, -, ht1, ht2, ht3, htP⟩ :=
    bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t hπ hsupp
  have htne : ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t ≠ 0 :=
    Function.mem_support.mp (hfin.mem_toFinset.mp hsupp)
  have hguard : ¬ (exponent t.1 + ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum ≠ l ∨
        ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.snd).sum ≠ m ∨ (t.2.1 : ℤ) < z ∨
        ¬ (t.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (theta j) ∧ 1 < m j)) := by
    intro hg
    apply htne
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact if_pos hg
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  rw [if_neg hguard, ht1, ht2, ht3, htP]

/-- The grouped coefficient equals the finite block sum over lists of blocks
in `A` with nonzero expansion summand. -/
theorem bulkGroupedCoeff_eq_sum_filter {L J H D : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] {I : Type*} [LinearOrder I]
    (theta : J → ℤ) (exponent : D → L) (b : Module.Basis I ℂ H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (d : D) (k : ℕ) (t : I) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) :
    bulkGroupedCoeff theta exponent b τ v d k t P l m =
      ∑ blocks ∈ (bulkAList_finite A hAfinite ((P.toMultiset.sort (· ≤ ·)).length + 1)
          (l - exponent d, m)).toFinset.filter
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
  have hsupp : ∀ F ∈ ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
        ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))),
      ∀ x, x ∉ A → F x = 0 := by
    intro F hF x hx
    simp only [List.mem_cons, List.mem_map] at hF
    rcases hF with rfl | ⟨i, -, rfl⟩
    · simp [hvsupp x.1 x.2 hx]
    · simp [hτsupp x.1 x.2 hx]
  show bulkFamilyProdList theta _ _ = _
  rw [bulkFamilyProdList_expand theta A hAfinite _ hsupp (l - exponent d, m)]
  show (∑ᶠ blocks, bulkExpandSummand theta _ (l - exponent d, m) blocks) = _
  refine finsum_eq_sum_of_support_subset _ ?_
  intro blocks hblocks
  rw [Function.mem_support] at hblocks
  by_cases hcond : blocks.length =
        ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
          ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).length ∧
      blocks.sum = (l - exponent d, m)
  · have hblocks' : bulkExpandSummand theta
        ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
          ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
        (l - exponent d, m) blocks ≠ 0 := hblocks
    simp only [bulkExpandSummand, if_pos hcond] at hblocks'
    have hprod0 : (((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
        ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i))).zipWith
          (fun F x => F x) blocks).prod ≠ 0 :=
      fun h0 => hblocks' (by simp [h0])
    have hmemA := bulkZipProd_mem_of_ne_zero A _ blocks hsupp (le_of_eq hcond.1) hprod0
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hblocks⟩)
    rw [(bulkAList_finite A hAfinite _ _).mem_toFinset]
    exact ⟨hcond.1.trans hFslen, hmemA, hcond.2⟩
  · simp only [bulkExpandSummand, if_neg hcond] at hblocks
    exact absurd rfl hblocks

/-- The sum of the grouped scalars over the raw tuples in the support mapping
to `q` equals the finite block expansion sum at `q`. -/
theorem bulkSum_filter_eq_expand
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
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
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
      ∑ blocks ∈ (bulkAList_finite A hAfinite ((q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1)
          (l - exponent q.1, m)).toFinset.filter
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
  have hsupp : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0 :=
    fun F hF => bulkGroupedFam_support b τ v A hτsupp hvsupp q.2.1 q.2.2.1 q.2.2.2 F hF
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
    simp only [bulkExpandSummand, if_pos hcond]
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
      (∀ y ∈ (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd), y ∈ A) ∧
      (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).length = word.length + 1 ∧
      (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).sum = (l - exponent q.1, m) := by
    intro t hπ htmem
    obtain ⟨hsuml, hsumm, hkge, hpair, hlabels, ht1, ht2, ht3, htP⟩ :=
      bulkRawCond_of_mem_support Y theta exponent character τ v B cor b deg l m z hfin q t hπ htmem
    have hlabels' : t.2.2.2.2.map Prod.fst = word := hlabels.trans hword.symm
    have hlen : (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).length = word.length + 1 := by
      have h1 : t.2.2.2.2.length = word.length := by
        have h2 : (t.2.2.2.2.map Prod.fst).length = word.length := by rw [hlabels']
        rwa [List.length_map] at h2
      simp only [List.length_cons, List.length_map, h1]
    refine ⟨?_, hlen, hsum_eq _ hsuml hsumm⟩
    intro y hy
    have hcoeff0 := hcoeff_t t hπ htmem
    obtain ⟨hv0, hτprod0⟩ := mul_ne_zero_iff.mp hcoeff0
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨factor, hfactor, rfl⟩
    · by_contra hnot
      exact hv0 (by simp [hvsupp t.2.2.2.1.1 t.2.2.2.1.2 hnot])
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
    · rw [(bulkAList_finite A hAfinite _ _).mem_toFinset]
      exact ⟨hlen, hmemA, hsum⟩
    · rw [hexpand_t t htπ htsupp]
      exact mul_ne_zero (hsignne _) (hcoeff_t t htπ htsupp)
  · intro blks hblks
    obtain ⟨hBq, hexpand0⟩ := Finset.mem_filter.mp hblks
    rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hBq
    obtain ⟨hlen, hmemA, hsum⟩ := hBq
    have hcond : blks.length = Fs.length ∧ blks.sum = (l - exponent q.1, m) :=
      ⟨hlen.trans hFslen.symm, hsum⟩
    have hzip0 : (Fs.zipWith (fun F x => F x) blks).prod ≠ 0 := by
      intro h0
      apply hexpand0
      simp only [bulkExpandSummand, if_pos hcond, h0, mul_zero]
    obtain ⟨htupmem, htupπ⟩ := bulkTuple_mem_support_of_prod_ne_zero Y theta exponent character A
      τ v B cor b deg l m z hm hfin q blks hlen hmemA hsum hz hchar hzip0 hG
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
    rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hBq
    obtain ⟨hlen, -, -⟩ := hBq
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

/-- Grouping of the ordinary Fourier solution by primary monomial: at an
odd-squarefree bulk monomial `m`, `out l m z` is the sum over curve class, loop level,
test basis index and primary monomial of the character times the grouped coefficient
times the fundamental solution value. -/
theorem ordinaryFourierSolutionValue_grouped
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
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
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
      have hstep := bulkGroupedCoeff_eq_sum_filter theta exponent b τ v A hAfinite hτsupp hvsupp
        q.1 q.2.1 q.2.2.1 q.2.2.2 l m
      obtain ⟨blocks, hblocks2, hblocks0⟩ : ∃ blocks,
          blocks ∈ (bulkAList_finite A hAfinite ((q.2.2.2.toMultiset.sort (· ≤ ·)).length + 1)
              (l - exponent q.1, m)).toFinset.filter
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
      rw [(bulkAList_finite A hAfinite _ _).mem_toFinset] at hBq
      obtain ⟨hlen, hmemA, hsum⟩ := hBq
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
        simp only [bulkExpandSummand, if_pos hcond, h0, mul_zero]
      obtain ⟨htupmem, htupπ⟩ := bulkTuple_mem_support_of_prod_ne_zero Y theta exponent character A
        τ v B cor b deg l m z hm hfin q blocks hlen hmemA hsum hzq hchar0 hzip0 hGq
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
      · have hbij := (bulkSum_filter_eq_expand Y theta exponent character τ v B cor b deg A
            hAfinite hτsupp hvsupp l m z hm hfin q hzq hchar0 hG0).trans
          (bulkGroupedCoeff_eq_sum_filter theta exponent b τ v A hAfinite hτsupp hvsupp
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

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.convolution_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_sum
public import Mathlib.Data.Finsupp.Interval

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- If the positive input and the parameter `τ` are supported in a submonoid
`C` of exponents and the Novikov exponents land in `C`, then every nonzero
solution value has its exponent in `C`. -/
theorem ordinaryFourierSolutionValue_out_mem_cone
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {C : AddSubmonoid L} (hexp : ∀ d, exponent d ∈ C)
    (hτ : ∀ l m, τ l m ≠ 0 → l ∈ C)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (hvA : ∀ x n, v x n ≠ 0 → x ∈ C)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (x : L) (n : J →₀ ℕ) (z : ℤ) (hout : out x n z ≠ 0) : x ∈ C := by
  classical
  obtain ⟨M, b, deg, hb⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  have h1 := hv M b deg hb x n z
  obtain ⟨t, ht⟩ := finsum_ne_zero_exists (f :=
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v x n z) (by
      rw [← h1.2]; exact hout)
  obtain ⟨d, k, a, ⟨x', n'⟩, factors⟩ := t
  have hguard : ¬ (exponent d + ((((x', n') :: factors.map Prod.snd)).map Prod.fst).sum ≠ x ∨
      ((((x', n') :: factors.map Prod.snd)).map Prod.snd).sum ≠ n ∨ (k : ℤ) < z ∨
      ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
      (∃ j, Odd (bulkDegree j) ∧ 1 < n j)) := by
    intro hg
    apply ht
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact ite_eq_left hg
  have hcon := hguard
  push Not at hcon
  obtain ⟨hexp_eq, -, -, -, -⟩ := hcon
  have hcoeff : ((b.repr ((v x' n').coeff k)) a) *
      (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod ≠ 0 := by
    intro h0
    apply ht
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs with hg2
    · exact absurd hg2 hguard
    · simp [h0]
  have hvne : v x' n' ≠ 0 := by
    intro hv0
    apply hcoeff
    simp [hv0]
  have hτf : ∀ y ∈ factors, τ y.2.1 y.2.2 ≠ 0 := by
    intro y hy hτ0
    apply ht
    have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by simp [hτ0]⟩)
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs
    · rfl
    · simp [hprod0]
  have hsumC : ∀ l : List L, (∀ p ∈ l, p ∈ C) → l.sum ∈ C := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hh
      simp only [List.sum_cons]
      exact add_mem (hh a (by simp)) (ih fun p hp => hh p (List.mem_cons_of_mem a hp))
  have hpositions : (factors.map Prod.snd).map Prod.fst = factors.map (fun y => y.2.1) := by
    simp [List.map_map]
  have hsumpos : ((factors.map Prod.snd).map Prod.fst).sum ∈ C := by
    rw [hpositions]
    refine hsumC _ fun p hp => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact hτ y.2.1 y.2.2 (hτf y hy)
  have hexp_eq' : exponent d + (x' + ((factors.map Prod.snd).map Prod.fst).sum) = x := by
    simpa using hexp_eq
  rw [← hexp_eq']
  exact add_mem (hexp d) (add_mem (hvA x' n' hvne) hsumpos)

/-- Only finitely many convolution terms `(d0, m0, q)` below a given exponent
and monomial have a nonzero coefficient, given finitely many shifts below the
exponent in the cone. -/
theorem ordinaryFourierSolutionValue_convolution_bound
    {L J : Type} [AddCommGroup L] [LinearOrder J] {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    {C : AddSubmonoid L} (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite)
    (l : L) (m : J →₀ ℕ) :
    {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      l - shift t.1 ∈ C ∧ t.2.1 ≤ m ∧ ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0}.Finite := by
  classical
  have hcoefffin : ∀ (d0 : Dm) (m0 : J →₀ ℕ),
      {q : (B × ℕ) × ℕ | ((p d0 m0 q.1).coeff q.2) ≠ 0}.Finite :=
    fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)
  have hm0fin : {m0 : J →₀ ℕ | m0 ≤ m}.Finite := by
    show (Set.Iic m).Finite
    rw [← Finset.coe_Iic]
    exact (Finset.Iic m).finite_toSet
  refine Set.Finite.subset
    ((hdfin l).biUnion fun d0 _ => hm0fin.biUnion fun m0 _ =>
      (hcoefffin d0 m0).image (fun q => (d0, m0, q))) ?_
  rintro ⟨d0, m0, q⟩ ⟨hd0, hm0, hc⟩
  exact Set.mem_biUnion hd0 (Set.mem_biUnion hm0 ⟨q, hc, rfl⟩)


open scoped Classical in
/-- The input convolution form is the single sum over convolution terms. -/
theorem ordinaryFourierSolutionValue_convolution_formV
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ) {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {C : AddSubmonoid L}
    (hvA : ∀ a x n, vA a x n ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    ∀ l m,
      (if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then
        (0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2))) =
      ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            (Polynomial.X ^ t.2.2.1.2 *
              vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1))) := by
  classical
  have hcoefffin : ∀ (d0 : Dm) (m0 : J →₀ ℕ),
      {q : (B × ℕ) × ℕ | ((p d0 m0 q.1).coeff q.2) ≠ 0}.Finite :=
    fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)
  have hbound : ∀ (l : L) (m : J →₀ ℕ),
      {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        l - shift t.1 ∈ C ∧ t.2.1 ≤ m ∧ ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0}.Finite :=
    fun l m => ordinaryFourierSolutionValue_convolution_bound p shift hdfin l m
  have hsgn_eq : ∀ (m m0 m2 : J →₀ ℕ), m0 + m2 = m →
      (∀ j, Odd (bulkDegree j) → m j ≤ 1) →
      (if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0) =
        bulkKoszulSign bulkDegree (m0.toMultiset.sort (fun a b : J => a ≤ b) ++
          m2.toMultiset.sort (fun a b : J => a ≤ b)).get := by
    intro m m0 m2 hm hoddfree
    have hm0 : m0 ≤ m := by
      rw [← hm]
      intro j
      show m0 j ≤ (m0 + m2) j
      simp only [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hsub : m - m0 = m2 := by
      ext j
      have hj : m0 j + m2 j = m j := by
        have hjm : (m0 + m2) j = m j := by rw [hm]
        exact hjm
      show m j - m0 j = m2 j
      omega
    rw [ite_eq_left ⟨hm0, hoddfree⟩, hsub]
  intro l m
  by_cases hodd : ∃ j, Odd (bulkDegree j) ∧ 1 < m j
  · rw [ite_eq_left hodd]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
    have hs0 : (if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree
          (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) = 0 :=
      ite_eq_right (fun h => by
        obtain ⟨j, hj, hgt⟩ := hodd
        exact not_lt.mpr (h.2 j hj) hgt)
    simp [hs0]
  · rw [ite_eq_right hodd]
    have hoddfree : ∀ j, Odd (bulkDegree j) → m j ≤ 1 :=
      fun j hj => not_lt.mp (fun hgt => hodd ⟨j, hj, hgt⟩)
    set signF : (J →₀ ℕ) → (J →₀ ℕ) → ℤ := fun m0 _ =>
      if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree
          (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0 with hsignFdef
    set gF : Dm → (J →₀ ℕ) → ((B × ℕ) × ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
      fun d0 m0 q => ((p d0 m0 q.1).coeff q.2) •
        (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift d0) (m - m0)) with hgFdef
    have hg0 : ∀ (d0 : Dm) (m0 : J →₀ ℕ) (q : (B × ℕ) × ℕ), ¬ m0 ≤ m →
        signF m0 (m - m0) • gF d0 m0 q = 0 := by
      intro d0 m0 q hm0
      have h0 : (if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0) = 0 :=
        ite_eq_right (fun h => hm0 h.1)
      simp only [hsignFdef, h0, zero_smul]
    have hgfinq : ∀ (d0 : Dm) (m0 : J →₀ ℕ),
        {q : (B × ℕ) × ℕ | gF d0 m0 q ≠ 0}.Finite := by
      intro d0 m0
      refine (hcoefffin d0 m0).subset fun q hq h0 => hq ?_
      simp only [hgFdef, h0, zero_smul]
    have hgfin : {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        signF t.2.1 (m - t.2.1) • gF t.1 t.2.1 t.2.2 ≠ 0}.Finite := by
      refine (hbound l m).subset fun t ht => ?_
      have hc : ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 :=
        fun h0 => ht (by simp only [hgFdef, h0, zero_smul, smul_zero])
      have hsgn : signF t.2.1 m ≠ 0 := by
        intro h0
        apply ht
        have heq : signF t.2.1 (m - t.2.1) = signF t.2.1 m := rfl
        rw [heq, h0]
        exact zero_smul _ _
      have hvne : vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1) ≠ 0 :=
        fun h0 => ht (by simp only [hgFdef, h0, mul_zero, smul_zero])
      exact ⟨hvA _ _ _ hvne, (convolutionSign_ne_zero bulkDegree t.2.1 m hsgn).1, hc⟩
    calc (∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2)))
        = ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
            signF s.2.1.1 s.2.1.2 •
              (∑ᶠ q : (B × ℕ) × ℕ, gF s.1 s.2.1.1 q) :=
          finsum_congr fun s => by
            have hm2 : m - s.2.1.1 = s.2.1.2 := by
              ext j
              have hj : s.2.1.1 j + s.2.1.2 j = m j := by
                have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
                exact hjm
              show m j - s.2.1.1 j = s.2.1.2 j
              omega
            rw [← hsgn_eq m s.2.1.1 s.2.1.2 s.2.2 hoddfree]
            simp only [hsignFdef, hgFdef]
            rw [hm2]
      _ = ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
            signF t.2.1 (m - t.2.1) • gF t.1 t.2.1 t.2.2 :=
          finsum_convolution_eq signF gF hg0 hgfinq hgfin
      _ = _ := finsum_congr fun t => by
            simp only [hsignFdef, hgFdef]; rw [smul_comm]

open scoped Classical in
/-- The output convolution form is the single sum over convolution terms. -/
theorem ordinaryFourierSolutionValue_convolution_formO
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ) {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (outA : B × ℕ → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {C : AddSubmonoid L}
    (houtA : ∀ a x n z, outA a x n z ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    ∀ l m z,
      (if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then
        (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              outA (q.1.1, q.2) (l - shift s.1) s.2.1.2 (z - q.1.2))) =
      ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            outA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1) (z - t.2.2.1.2)) := by
  classical
  have hcoefffin : ∀ (d0 : Dm) (m0 : J →₀ ℕ),
      {q : (B × ℕ) × ℕ | ((p d0 m0 q.1).coeff q.2) ≠ 0}.Finite :=
    fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)
  have hbound : ∀ (l : L) (m : J →₀ ℕ),
      {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        l - shift t.1 ∈ C ∧ t.2.1 ≤ m ∧ ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0}.Finite :=
    fun l m => ordinaryFourierSolutionValue_convolution_bound p shift hdfin l m
  have hsgn_eq : ∀ (m m0 m2 : J →₀ ℕ), m0 + m2 = m →
      (∀ j, Odd (bulkDegree j) → m j ≤ 1) →
      (if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0) =
        bulkKoszulSign bulkDegree (m0.toMultiset.sort (fun a b : J => a ≤ b) ++
          m2.toMultiset.sort (fun a b : J => a ≤ b)).get := by
    intro m m0 m2 hm hoddfree
    have hm0 : m0 ≤ m := by
      rw [← hm]
      intro j
      show m0 j ≤ (m0 + m2) j
      simp only [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hsub : m - m0 = m2 := by
      ext j
      have hj : m0 j + m2 j = m j := by
        have hjm : (m0 + m2) j = m j := by rw [hm]
        exact hjm
      show m j - m0 j = m2 j
      omega
    rw [ite_eq_left ⟨hm0, hoddfree⟩, hsub]
  intro l m z
  by_cases hodd : ∃ j, Odd (bulkDegree j) ∧ 1 < m j
  · rw [ite_eq_left hodd]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
    have hs0 : (if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree
          (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) = 0 :=
      ite_eq_right (fun h => by
        obtain ⟨j, hj, hgt⟩ := hodd
        exact not_lt.mpr (h.2 j hj) hgt)
    simp [hs0]
  · rw [ite_eq_right hodd]
    have hoddfree : ∀ j, Odd (bulkDegree j) → m j ≤ 1 :=
      fun j hj => not_lt.mp (fun hgt => hodd ⟨j, hj, hgt⟩)
    set signF : (J →₀ ℕ) → (J →₀ ℕ) → ℤ := fun m0 _ =>
      if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree
          (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0 with hsignFdef
    set gF : Dm → (J →₀ ℕ) → ((B × ℕ) × ℕ) →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun d0 m0 q => ((p d0 m0 q.1).coeff q.2) •
        outA (q.1.1, q.2) (l - shift d0) (m - m0) (z - q.1.2) with hgFdef
    have hg0 : ∀ (d0 : Dm) (m0 : J →₀ ℕ) (q : (B × ℕ) × ℕ), ¬ m0 ≤ m →
        signF m0 (m - m0) • gF d0 m0 q = 0 := by
      intro d0 m0 q hm0
      have h0 : (if m0 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0) = 0 :=
        ite_eq_right (fun h => hm0 h.1)
      simp only [hsignFdef, h0, zero_smul]
    have hgfinq : ∀ (d0 : Dm) (m0 : J →₀ ℕ),
        {q : (B × ℕ) × ℕ | gF d0 m0 q ≠ 0}.Finite := by
      intro d0 m0
      refine (hcoefffin d0 m0).subset fun q hq h0 => hq ?_
      simp only [hgFdef, h0, zero_smul]
    have hgfin : {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        signF t.2.1 (m - t.2.1) • gF t.1 t.2.1 t.2.2 ≠ 0}.Finite := by
      refine (hbound l m).subset fun t ht => ?_
      have hc : ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 :=
        fun h0 => ht (by simp only [hgFdef, h0, zero_smul, smul_zero])
      have hsgn : signF t.2.1 m ≠ 0 := by
        intro h0
        apply ht
        have heq : signF t.2.1 (m - t.2.1) = signF t.2.1 m := rfl
        rw [heq, h0]
        exact zero_smul _ _
      have houtne : outA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1)
          (z - t.2.2.1.2) ≠ 0 :=
        fun h0 => ht (by simp only [hgFdef, h0, smul_zero])
      exact ⟨houtA _ _ _ _ houtne, (convolutionSign_ne_zero bulkDegree t.2.1 m hsgn).1, hc⟩
    calc (∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              outA (q.1.1, q.2) (l - shift s.1) s.2.1.2 (z - q.1.2)))
        = ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
            signF s.2.1.1 s.2.1.2 •
              (∑ᶠ q : (B × ℕ) × ℕ, gF s.1 s.2.1.1 q) :=
          finsum_congr fun s => by
            have hm2 : m - s.2.1.1 = s.2.1.2 := by
              ext j
              have hj : s.2.1.1 j + s.2.1.2 j = m j := by
                have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
                exact hjm
              show m j - s.2.1.1 j = s.2.1.2 j
              omega
            rw [← hsgn_eq m s.2.1.1 s.2.1.2 s.2.2 hoddfree]
            simp only [hsignFdef, hgFdef]
            rw [hm2]
      _ = ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
            signF t.2.1 (m - t.2.1) • gF t.1 t.2.1 t.2.2 :=
          finsum_convolution_eq signF gF hg0 hgfinq hgfin
      _ = _ := finsum_congr fun t => by
            simp only [hsignFdef, hgFdef]; rw [smul_comm]

open scoped Classical in
/-- A nonzero convolution term has a nonzero coefficient, its monomial is
below the target monomial, and its input factor is nonzero. -/
theorem ordinaryFourierSolutionValue_convolution_term_ne_zero
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ) {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ)) (l : L) (m : J →₀ ℕ)
    (ht : (((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
      ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
        (Polynomial.X ^ t.2.2.1.2 *
          vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1)))) ≠ 0) :
    ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
      vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1) ≠ 0 := by
  refine ⟨fun h0 => ht (by rw [h0]; exact zero_smul ℂ _), ?_, fun h0 => ht (by rw [h0, mul_zero, smul_zero, smul_zero])⟩
  have hsgn : (if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
      bulkKoszulSign bulkDegree
        (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) ≠ 0 :=
    fun h0 => ht (by rw [h0, zero_smul, smul_zero])
  exact (convolutionSign_ne_zero bulkDegree t.2.1 m hsgn).1

open scoped Classical in
/-- Every convolution term has the ordinary Fourier solution value given by
the same term applied to the solution values, via the one-term lemma. -/
theorem ordinaryFourierSolutionValue_convolution_term_all
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (outA : B × ℕ → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hA : ∀ a, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (vA a) (outA a)) :
    ∀ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
      OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
        (fun l m => ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            (Polynomial.X ^ t.2.2.1.2 *
              vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1))))
        (fun l m z => ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            outA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1) (z - t.2.2.1.2))) :=
    fun t => by
      have h3 := ordinaryFourierSolutionValue_convolution_term Y bulkDegree exponent
        character τ t.2.1 t.2.2.1.2 ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) (shift t.1)
        (hA (t.2.2.1.1, t.2.2.2))
      convert h3 using 2
      funext m; simp only [mul_smul_comm]

open scoped Classical in
/-- The finiteness data for the convolution finsum lemma: only finitely many
terms are nonzero at each exponent and monomial, and only finitely many
terms can contribute to a given raw summand. -/
theorem ordinaryFourierSolutionValue_convolution_finsum_data
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {C : AddSubmonoid L} (hexp : ∀ d, exponent d ∈ C)
    (hτ : ∀ l m, τ l m ≠ 0 → l ∈ C)
    (hvA : ∀ a x n, vA a x n ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    (∀ l m, {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      (((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
        ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
            bulkKoszulSign bulkDegree
              (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
          (Polynomial.X ^ t.2.2.1.2 *
            vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1)))) ≠ 0}.Finite ) ∧ (∀ l m, {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ∃ (d : effectiveNumericalCurveClasses Y.structureMap) (x : L) (n' : J →₀ ℕ)
        (positions : List (L × (J →₀ ℕ))),
        (((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ n' ∧ ∀ j, Odd (bulkDegree j) → n' j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (n' - t.2.1).toMultiset.sort).get else 0) •
            (Polynomial.X ^ t.2.2.1.2 *
              vA (t.2.2.1.1, t.2.2.2) (x - shift t.1) (n' - t.2.1)))) ≠ 0 ∧
          (∀ p ∈ positions, τ p.1 p.2 ≠ 0) ∧
            exponent d + (x + (positions.map Prod.fst).sum) = l ∧
            n' + (positions.map Prod.snd).sum = m}.Finite ) := by
  classical
  have hsumC : ∀ l : List L, (∀ p ∈ l, p ∈ C) → l.sum ∈ C := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hh
      simp only [List.sum_cons]
      exact add_mem (hh a (by simp)) (ih fun p hp => hh p (List.mem_cons_of_mem a hp))
  have hv : ∀ l m, {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      (((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
        ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
            bulkKoszulSign bulkDegree
              (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
          (Polynomial.X ^ t.2.2.1.2 *
            vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1)))) ≠ 0}.Finite := by
    intro l m
    refine (ordinaryFourierSolutionValue_convolution_bound p shift hdfin l m).subset
      fun t ht => ?_
    obtain ⟨hc, hle, hvne⟩ := ordinaryFourierSolutionValue_convolution_term_ne_zero
      Y bulkDegree p shift vA t l m ht
    exact ⟨hvA _ _ _ hvne, hle, hc⟩
  have hfin : ∀ l m, {t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ∃ (d : effectiveNumericalCurveClasses Y.structureMap) (x : L) (n' : J →₀ ℕ)
        (positions : List (L × (J →₀ ℕ))),
        (((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ n' ∧ ∀ j, Odd (bulkDegree j) → n' j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (n' - t.2.1).toMultiset.sort).get else 0) •
            (Polynomial.X ^ t.2.2.1.2 *
              vA (t.2.2.1.1, t.2.2.2) (x - shift t.1) (n' - t.2.1)))) ≠ 0 ∧
          (∀ p ∈ positions, τ p.1 p.2 ≠ 0) ∧
            exponent d + (x + (positions.map Prod.fst).sum) = l ∧
            n' + (positions.map Prod.snd).sum = m}.Finite := by
    intro l m
    refine (ordinaryFourierSolutionValue_convolution_bound p shift hdfin l m).subset
      fun t ht => ?_
    obtain ⟨d, x, n', positions, hvne, hτpos, hexp_eq, hm_eq⟩ := ht
    obtain ⟨hc, hle1, hvne'⟩ := ordinaryFourierSolutionValue_convolution_term_ne_zero
      Y bulkDegree p shift vA t x n' hvne
    have hcone : l - shift t.1 ∈ C := by
      have heq : l - shift t.1 =
          exponent d + (x - shift t.1) + (positions.map Prod.fst).sum := by
        rw [← hexp_eq]; abel
      rw [heq]
      exact add_mem (add_mem (hexp d) (hvA _ _ _ hvne'))
        (hsumC _ fun p hp => by
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
          exact hτ p0.1 p0.2 (hτpos p0 hp0))
    refine ⟨hcone, ?_, hc⟩
    intro j
    have h1j : t.2.1 j ≤ n' j := hle1 j
    have h2j : n' j ≤ m j := by
      have hmj : (n' + (positions.map Prod.snd).sum) j = m j := by rw [hm_eq]
      show n' j ≤ m j
      rw [← hmj]
      show n' j ≤ (n' + (positions.map Prod.snd).sum) j
      simp only [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    exact le_trans h1j h2j
  exact ⟨hv, hfin⟩

open scoped Classical in
/-- The single-sum form of a convolution of solution values: the finsum of
the convolution terms. -/
theorem ordinaryFourierSolutionValue_convolution_finsum
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {Dm B : Type} [Nonempty Dm] [Nonempty B]
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (outA : B × ℕ → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hA : ∀ a, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (vA a) (outA a))
    {C : AddSubmonoid L} (hexp : ∀ d, exponent d ∈ C)
    (hτ : ∀ l m, τ l m ≠ 0 → l ∈ C)
    (hvA : ∀ a x n, vA a x n ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            (Polynomial.X ^ t.2.2.1.2 *
              vA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1))))
      (fun l m z => ∑ᶠ t : Dm × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) •
          ((if t.2.1 ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
              bulkKoszulSign bulkDegree
                (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get else 0) •
            outA (t.2.2.1.1, t.2.2.2) (l - shift t.1) (m - t.2.1) (z - t.2.2.1.2))) := by
  classical
  haveI : Nonempty (J →₀ ℕ) := ⟨0⟩
  have hdata := ordinaryFourierSolutionValue_convolution_finsum_data Y bulkDegree exponent τ
    p shift vA hexp hτ hvA hdfin
  refine ordinaryFourierSolutionValue_finsum Y bulkDegree exponent character τ _ _
    (fun t => ordinaryFourierSolutionValue_convolution_term_all Y bulkDegree exponent
      character τ p shift vA outA hA t) hdata.1 hdata.2

open scoped Classical in
/-- The convolution of a positive input `p` with positive inputs `vA a` has,
for one target `Y`, the ordinary Fourier solution value given by the same
convolution of the solution values, provided the shifted exponents of the
input terms stay in a cone `C` containing the Novikov exponents, the support
of `τ` and the supports of the `vA a`, with only finitely many shifts below
each exponent. -/
theorem ordinaryFourierSolutionValue_convolution
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {Dm B : Type} [Nonempty Dm] [Nonempty B]
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (outA : B × ℕ → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hA : ∀ a, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (vA a) (outA a))
    {C : AddSubmonoid L} (hexp : ∀ d, exponent d ∈ C)
    (hτ : ∀ l m, τ l m ≠ 0 → l ∈ C)
    (hvA : ∀ a x n, vA a x n ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2)))
      (fun l m z => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              outA (q.1.1, q.2) (l - shift s.1) s.2.1.2 (z - q.1.2))) := by
  have houtA : ∀ a x n z, outA a x n z ≠ 0 → x ∈ C := fun a x n z hz =>
    ordinaryFourierSolutionValue_out_mem_cone Y bulkDegree exponent character τ hexp hτ
      (fun x' n' hx => hvA a x' n' hx) (hA a) x n z hz
  have hsum := ordinaryFourierSolutionValue_convolution_finsum Y bulkDegree exponent
    character τ p shift vA outA hA hexp hτ hvA hdfin
  rw [funext fun l => funext fun m =>
      ordinaryFourierSolutionValue_convolution_formV Y bulkDegree p shift vA hvA hdfin l m,
    funext fun l => funext fun m => funext fun z =>
      ordinaryFourierSolutionValue_convolution_formO Y bulkDegree p shift outA houtA hdfin l m z]
  exact hsum

open scoped Classical in
/-- A nonzero coefficient of a convolution form comes from a single term: a
nonzero coefficient of `p`, a monomial `m₀ ≤ m`, a loop power `k₀ ≤ K`, and a
nonzero coefficient of the corresponding input. -/
theorem ordinaryFourierSolutionValue_convolution_extract
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ) {Dm B : Type}
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (m : J →₀ ℕ) (K n : ℕ)
    (h : ((if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2))).coeff K) n ≠ 0) :
    ∃ (d0 : Dm) (m0 : J →₀ ℕ) (b : B) (k0 n0 : ℕ), ((p d0 m0 (b, k0)).coeff n0) ≠ 0 ∧
      m0 ≤ m ∧ k0 ≤ K ∧ ((vA (b, n0) (l - shift d0) (m - m0)).coeff (K - k0)) n ≠ 0 ∧
      ∀ j, Odd (bulkDegree j) → m j ≤ 1 := by
  classical
  have hodd : ¬ ∃ j, Odd (bulkDegree j) ∧ 1 < m j := by
    intro hodd
    rw [ite_eq_left hodd] at h
    simp only [Polynomial.coeff_zero, DFinsupp.zero_apply, ne_eq, not_true_eq_false] at h
  rw [ite_eq_right hodd] at h
  set L1 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →+
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    ⟨⟨fun q => q.coeff K, Polynomial.coeff_zero K⟩,
      fun q1 q2 => Polynomial.coeff_add q1 q2 K⟩ with hL1def
  set L2 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →+ _ :=
    ⟨⟨fun x => x n, rfl⟩, fun x y => rfl⟩ with hL2def
  have hL : (L2.comp L1) (∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2))) ≠ 0 := by
    exact h
  obtain ⟨s, hs⟩ := finsum_ne_zero_exists_map (L2.comp L1) hL
  have hLq : (L2.comp L1) (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
      (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2)) ≠ 0 := by
    intro h0
    exact hs (by rw [map_zsmul, h0, smul_zero])
  obtain ⟨q, hq⟩ := finsum_ne_zero_exists_map (L2.comp L1) hLq
  obtain ⟨⟨b, k0⟩, n0⟩ := q
  have hc : ((p s.1 s.2.1.1 (b, k0)).coeff n0) ≠ 0 := fun h0 => hq (by dsimp only; rw [h0, zero_smul, map_zero])
  have hbase : (L2.comp L1)
      (Polynomial.X ^ k0 * vA (b, n0) (l - shift s.1) s.2.1.2) ≠ 0 := by
    intro h0
    apply hq
    dsimp only
    have hsm : (L2.comp L1) (((p s.1 s.2.1.1 (b, k0)).coeff n0) •
        (Polynomial.X ^ k0 * vA (b, n0) (l - shift s.1) s.2.1.2)) =
        ((p s.1 s.2.1.1 (b, k0)).coeff n0) •
          (L2.comp L1) (Polynomial.X ^ k0 * vA (b, n0) (l - shift s.1) s.2.1.2) := by
      rfl
    rw [hsm, h0, smul_zero]
  have h1 : (((Polynomial.X ^ k0 *
      vA (b, n0) (l - shift s.1) s.2.1.2).coeff K)) n ≠ 0 := by
    exact hbase
  rw [Polynomial.coeff_X_pow_mul'] at h1
  have hkK : k0 ≤ K := by
    by_contra hcon
    rw [if_neg hcon] at h1
    exact h1 rfl
  rw [if_pos hkK] at h1
  have hm2 : m - s.2.1.1 = s.2.1.2 := by
    ext j
    have hj : s.2.1.1 j + s.2.1.2 j = m j := by
      have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
      exact hjm
    show m j - s.2.1.1 j = s.2.1.2 j
    omega
  rw [← hm2] at h1
  refine ⟨s.1, s.2.1.1, b, k0, n0, hc, ?_, hkK, h1, ?_⟩
  · intro j
    show s.2.1.1 j ≤ m j
    have hmj : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
    rw [← hmj]
    show s.2.1.1 j ≤ (s.2.1.1 + s.2.1.2) j
    simp only [Finsupp.add_apply]
    exact Nat.le_add_right _ _
  · intro j hj
    exact not_lt.mp (fun hgt => hodd ⟨j, hj, hgt⟩)

end HodgeAtoms

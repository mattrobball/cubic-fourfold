module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.List.Sort
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Complex.Basic

public noncomputable section

open Polynomial

namespace HodgeAtoms

/-- Let `HW` and `Hs` be modules with perfect pairings `BW` and `Bs` (`Polynomial ℂ`-linear on
`HW`, `ℂ`-linear on `Hs`), let `res : HW →+ Hs` be surjective with `Bs (res x) (res y) =
c * (BW x y).coeff s` for every `x y`, and let `F : Module.Dual (Polynomial ℂ) HW` and
`Fs : Module.Dual ℂ Hs` satisfy `Fs (res y) = c * (F y).coeff s` for every `y`. Then
`res` carries the `BW`-dual of `F` to the `Bs`-dual of `Fs`. -/
theorem stage_symm {HW Hs : Type*} [AddCommGroup HW] [Module (Polynomial ℂ) HW]
    [AddCommGroup Hs] [Module ℂ Hs]
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs) (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (F : Module.Dual (Polynomial ℂ) HW) (Fs : Module.Dual ℂ Hs)
    (hF : ∀ y, Fs (res y) = c * (F y).coeff s) :
    res (BW.symm F) = Bs.symm Fs := by
  apply Bs.injective
  ext z
  obtain ⟨y, rfl⟩ := hsurj z
  rw [hP, BW.apply_symm_apply, Bs.apply_symm_apply, hF]

/-- Let `e : J ↪o I` be an order embedding between linearly ordered index types,
`w : I → ℤ` a sign weight, and `m : J →₀ ℕ` a bulk monomial. The left Fourier coefficient of
`m.mapDomain e` at `e j` equals the left Fourier coefficient of `m` at `j` with weight `w ∘ e`. -/
theorem fourierLeft_mapDomain_orderEmb {J I : Type*} [LinearOrder J] [LinearOrder I]
    (e : J ↪o I) (w : I → ℤ) (j : J) (m : J →₀ ℕ) :
    fourierLeftBulkCoefficient w (e j) (m.mapDomain e) =
      fourierLeftBulkCoefficient (fun x => w (e x)) j m := by
  classical
  have hcond : (∃ i, Odd (w i) ∧ 1 < (m.mapDomain e) i + Finsupp.single (e j) (1 : ℕ) i) ↔
      (∃ i, Odd ((fun x => w (e x)) i) ∧ 1 < m i + Finsupp.single j (1 : ℕ) i) := by
    constructor
    · rintro ⟨i, hi1, hi2⟩
      by_cases hrange : i ∈ Set.range e
      · obtain ⟨j', rfl⟩ := hrange
        have happ : Finsupp.single (e j) (1 : ℕ) (e j') = Finsupp.single j (1 : ℕ) j' := by
          by_cases h' : j' = j
          · subst h'; simp
          · have hne : e j' ≠ e j := fun h => h' (e.injective h)
            rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne h']
        refine ⟨j', hi1, ?_⟩
        rwa [Finsupp.mapDomain_apply_of_injective e.injective, happ] at hi2
      · exfalso
        have h1 : m.mapDomain e i = 0 :=
          Finsupp.mapDomain_of_notMem_range m i hrange
        have h2 : Finsupp.single (e j) (1 : ℕ) i = 0 :=
          Finsupp.single_eq_of_ne (fun h : i = e j => hrange ⟨j, h.symm⟩)
        rw [h1, h2] at hi2
        omega
    · rintro ⟨j', hj1, hj2⟩
      refine ⟨e j', hj1, ?_⟩
      rw [Finsupp.mapDomain_apply_of_injective e.injective]
      have happ : Finsupp.single (e j) (1 : ℕ) (e j') = Finsupp.single j (1 : ℕ) j' := by
        by_cases h' : j' = j
        · subst h'; simp
        · have hne : e j' ≠ e j := fun h => h' (e.injective h)
          rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne h']
      rw [happ]
      exact hj2
  have hsum : (m.mapDomain e).sum (fun i n => if i < e j ∧ Odd (w i) then n else 0) =
      m.sum (fun i n => if i < j ∧ Odd ((fun x => w (e x)) i) then n else 0) := by
    have hz : ∀ b, (if b < e j ∧ Odd (w b) then (0 : ℕ) else 0) = 0 :=
      fun b => by by_cases hb : b < e j ∧ Odd (w b) <;> simp [hb]
    have ha : ∀ b m₁ m₂, (if b < e j ∧ Odd (w b) then m₁ + m₂ else 0) =
        (if b < e j ∧ Odd (w b) then m₁ else 0) +
          (if b < e j ∧ Odd (w b) then m₂ else 0) :=
      fun b m₁ m₂ => by by_cases hb : b < e j ∧ Odd (w b) <;> simp [hb]
    rw [Finsupp.sum_mapDomain_index (h := fun (i : I) (n : ℕ) =>
      if i < e j ∧ Odd (w i) then n else 0) hz ha]
    refine Finsupp.sum_congr fun i _ => ?_
    simp only [e.lt_iff_lt]
  have happ1 : (m.mapDomain e) (e j) = m j :=
    Finsupp.mapDomain_apply_of_injective e.injective m j
  rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def]
  by_cases h : ∃ i, Odd (w i) ∧ 1 < (m.mapDomain e) i + Finsupp.single (e j) 1 i
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hcond.mpr h2)), hsum, happ1]

/-- The Koszul sign of a list mapped along an order embedding `e : J ↪o I` equals the Koszul
sign of the list with weight `w ∘ e`. -/
theorem bulkKoszulSign_map_get {J I : Type*} [LinearOrder J] [LinearOrder I]
    (e : J ↪o I) (w : I → ℤ) (l : List J) :
    bulkKoszulSign w (l.map e).get =
      bulkKoszulSign (fun x => w (e x)) l.get := by
  induction l with
  | nil =>
    rw [bulkKoszulSign_empty, bulkKoszulSign_empty]
  | cons y t ih =>
    rw [List.map_cons, bulkKoszulSign_succ w (ℓ := (e y :: t.map e).get),
      bulkKoszulSign_succ (fun x => w (e x)) (ℓ := (y :: t).get)]
    have htail : (fun i : Fin (t.map e).length => (e y :: t.map e).get i.succ) =
        (t.map e).get :=
      funext fun i => List.get_cons_succ
    have htail' : (fun i : Fin t.length => (y :: t).get i.succ) = t.get :=
      funext fun i => List.get_cons_succ
    rw [htail, htail', List.ofFn_get, List.ofFn_get, List.countP_map]
    congr 1
    · congr 1
      refine List.countP_congr fun x _ => ?_
      simp only [Function.comp_apply, List.get_cons_zero, e.lt_iff_lt]
      exact (decide_eq_true_iff).symm

/-- The Koszul sign of the concatenated sorted monomials of `m₁.mapDomain e` and `m₂.mapDomain e`
equals the Koszul sign of the concatenated sorted monomials of `m₁` and `m₂` with weight
`w ∘ e`, for an order embedding `e : J ↪o I`. -/
theorem koszul_mapDomain_orderEmb {J I : Type*} [LinearOrder J] [LinearOrder I]
    (e : J ↪o I) (w : I → ℤ) (m₁ m₂ : J →₀ ℕ) :
    bulkKoszulSign w ((m₁.mapDomain e).toMultiset.sort (· ≤ ·) ++
        (m₂.mapDomain e).toMultiset.sort (· ≤ ·)).get =
      bulkKoszulSign (fun x => w (e x))
        (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get := by
  classical
  have hsort : ∀ mm : J →₀ ℕ,
      (mm.mapDomain e).toMultiset.sort (· ≤ ·) =
        (mm.toMultiset.sort (· ≤ ·)).map e := by
    intro mm
    rw [← Finsupp.toMultiset_map]
    exact (Multiset.map_sort (f := ⇑e) (s := mm.toMultiset) (r := (· ≤ ·)) (r' := (· ≤ ·))
      (fun a _ b _ => (e.le_iff_le).symm)).symm
  rw [hsort m₁, hsort m₂, ← List.map_append]
  exact bulkKoszulSign_map_get e w _

/-- If `Bs (res x) (res y) = c * (BW x y).coeff s` for all `y` and the coordinates of `x` have
degree at most `s` with `c ≠ 0`, then `res x = 0` forces every coefficient `(bW.repr x i).coeff l`
with `l ≤ s` to vanish. No degree bound is needed. -/
theorem stage_coeff_eq_zero_of_res_eq_zero {L s : ℕ} {HW Hs : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs) (c : ℂ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (hcnz : c ≠ 0)
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
    {x : HW} (hres : res x = 0) (i : Fin (L + 1)) (l : ℕ) (hl : l ≤ s) :
    (bW.repr x i).coeff l = 0 := by
  classical
  have := Module.Free.of_basis bW
  have := Module.Finite.of_basis bW
  have := Module.IsReflexive.of_finite_of_free (R := Polynomial ℂ) (M := HW)
  set yᵢ := (Module.evalEquiv (Polynomial ℂ) HW).symm
    (bW.coord i ∘ₗ BW.symm.toLinearMap) with hyᵢ
  have hev : ∀ v : HW, ∀ φ : Module.Dual (Polynomial ℂ) HW,
      (Module.evalEquiv (Polynomial ℂ) HW) v φ = φ v := fun v φ => rfl
  have hrepr : ∀ v : HW, (BW v) yᵢ = bW.repr v i := fun v => by
    have h2 : (bW.coord i ∘ₗ BW.symm.toLinearMap) (BW v) = bW.repr v i := by
      have hsymm : BW.symm.toLinearMap (BW v) = v := LinearEquiv.symm_apply_apply BW v
      rw [LinearMap.comp_apply, hsymm, Module.Basis.coord_apply]
    have h3 : ((Module.evalEquiv (Polynomial ℂ) HW) yᵢ) (BW v) = (BW v) yᵢ := rfl
    rw [← h2, ← h3, hyᵢ,
      LinearEquiv.apply_symm_apply (Module.evalEquiv (Polynomial ℂ) HW)
        (bW.coord i ∘ₗ BW.symm.toLinearMap)]
  have hres0 : Bs (res x) (res ((Polynomial.X : Polynomial ℂ) ^ (s - l) • yᵢ)) = 0 := by
    rw [hres, map_zero, LinearMap.zero_apply]
  have hcalc : Bs (res x) (res ((Polynomial.X : Polynomial ℂ) ^ (s - l) • yᵢ)) =
      c * (bW.repr x i).coeff l := by
    rw [hP x]
    congr 1
    rw [map_smul, smul_eq_mul, hrepr]
    have h := Polynomial.coeff_X_pow_mul (bW.repr x i) (s - l) l
    rwa [Nat.add_sub_cancel' hl] at h
  rw [hcalc] at hres0
  have hne : c * (bW.repr x i).coeff l = 0 := hres0
  rcases mul_eq_zero.mp hne with hc | hlc
  · exact absurd hc hcnz
  · exact hlc

/-- If every coordinate polynomial of `x` in the basis `bW` has degree at most `s`,
`Bs (res x) (res y) = c * (BW x y).coeff s` for all `y`, `c ≠ 0` and `res x = 0`,
then `x = 0`. -/
theorem stage_no_kernel {L s : ℕ} {HW Hs : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs) (c : ℂ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (hcnz : c ≠ 0)
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
    {x : HW} (hdeg : ∀ i, (bW.repr x i).natDegree ≤ s) (hres : res x = 0) :
    x = 0 := by
  classical
  have hzero : bW.repr x = 0 := by
    refine Finsupp.ext fun i => Polynomial.ext fun l => ?_
    by_cases hl : l ≤ s
    · exact stage_coeff_eq_zero_of_res_eq_zero (L := L) (s := s) BW Bs res c hP hcnz
        bW hres i l hl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg i) (Nat.lt_of_not_ge hl))
  exact bW.repr.injective (by rw [hzero, map_zero])

end HodgeAtoms

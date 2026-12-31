module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Algebra.BigOperators.Ring.SquareZero
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `c` commutes with `y` and `c * c = 0`, then `(c + y) ^ m * c = y ^ m * c`. -/
theorem add_pow_mul_of_commute_of_mul_self_eq_zero {R : Type*} [Semiring R] {c y : R}
    (h : Commute c y) (hc : c * c = 0) (m : ℕ) : (c + y) ^ m * c = y ^ m * c := by
  cases m with
  | zero => simp
  | succ k =>
    rw [h.add_pow_succ_of_mul_self_eq_zero hc, add_mul, smul_mul_assoc, mul_assoc,
      ← (h.pow_right k).eq, ← mul_assoc, hc, zero_mul, smul_zero, add_zero]

/-- For pairwise commuting square-zero elements `x i`, `(∑ i ∈ T, x i) ^ #T = #T! • ∏ i ∈ T, x i`. -/
theorem sum_pow_card_of_pairwise_commute_of_mul_self_eq_zero {R ι : Type*} [Semiring R]
    (T : Finset ι) (x : ι → R) (hc : Pairwise (Function.onFun Commute x))
    (hx : ∀ i ∈ T, x i * x i = 0) :
    (∑ i ∈ T, x i) ^ T.card = T.card.factorial • T.noncommProd x (hc.set_pairwise _) := by
  rw [Finset.sum_pow_of_pairwise_commute_of_mul_self_eq_zero T x hc hx, Finset.powersetCard_self,
    Finset.sum_singleton]

/-- For `N` pairwise commuting square-zero elements `x i` with sum `X`,
`X ^ (N - 1) * x j = (N - 1)! • ∏ i, x i`. -/
theorem sum_pow_card_pred_mul_of_mul_self_eq_zero {R ι : Type*} [Semiring R] [Fintype ι] (x : ι → R) (hc : Pairwise (Function.onFun Commute x))
    (hx : ∀ i, x i * x i = 0) (j : ι) :
    (∑ i, x i) ^ (Fintype.card ι - 1) * x j =
      (Fintype.card ι - 1).factorial • Finset.univ.noncommProd x (hc.set_pairwise _) := by
  classical
  have hj : j ∈ Finset.univ := Finset.mem_univ j
  have hcomm : Commute (x j) (∑ i ∈ Finset.univ.erase j, x i) :=
    Commute.sum_right _ _ _ fun i hi ↦ hc (Finset.ne_of_mem_erase hi).symm
  have hcard : (Finset.univ.erase j).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_univ]
  rw [← Finset.add_sum_erase _ _ hj, add_pow_mul_of_commute_of_mul_self_eq_zero hcomm (hx j),
    ← hcard, sum_pow_card_of_pairwise_commute_of_mul_self_eq_zero _ x hc (fun i _ ↦ hx i),
    smul_mul_assoc]
  congr 1
  exact Finset.noncommProd_erase_mul _ hj x _

/-- For `N` pairwise commuting square-zero elements `x i` with sum `X` and `i ≠ j`,
`X ^ (N - 2) * (x i * x j) = (N - 2)! • ∏ k, x k`. -/
theorem sum_pow_card_sub_two_mul_mul_of_mul_self_eq_zero {R ι : Type*} [Semiring R] [Fintype ι] (x : ι → R) (hc : Pairwise (Function.onFun Commute x))
    (hx : ∀ i, x i * x i = 0) {i j : ι} (hij : i ≠ j) :
    (∑ k, x k) ^ (Fintype.card ι - 2) * (x i * x j) =
      (Fintype.card ι - 2).factorial • Finset.univ.noncommProd x (hc.set_pairwise _) := by
  classical
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hcommi : Commute (x i) (∑ k ∈ Finset.univ.erase i, x k) :=
    Commute.sum_right _ _ _ fun k hk ↦ hc (Finset.ne_of_mem_erase hk).symm
  have hcommj : Commute (x j) (∑ k ∈ (Finset.univ.erase i).erase j, x k) :=
    Commute.sum_right _ _ _ fun k hk ↦ hc (Finset.ne_of_mem_erase hk).symm
  have hcard : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]; omega
  rw [← mul_assoc, ← Finset.add_sum_erase _ _ hi,
    add_pow_mul_of_commute_of_mul_self_eq_zero hcommi (hx i),
    mul_assoc, (hc hij).eq, ← mul_assoc, ← Finset.add_sum_erase _ _ hj,
    add_pow_mul_of_commute_of_mul_self_eq_zero hcommj (hx j), ← hcard,
    sum_pow_card_of_pairwise_commute_of_mul_self_eq_zero _ x hc (fun k _ ↦ hx k),
    smul_mul_assoc, smul_mul_assoc]
  congr 1
  exact (congrArg (· * x i) (Finset.noncommProd_erase_mul _ hj x _)).trans
    (Finset.noncommProd_erase_mul _ hi x _)

/-- In a unitary frame `e₁, …, eₙ, J e₁, …, J eₙ` of a real inner product space of dimension
`2 n ≥ 2` with orthogonal complex structure `J`, the Kähler two-vector is `∑ⱼ eⱼ ∧ J eⱼ`. -/
theorem kahlerForm_eq_sum_unitaryFrame (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n) (hn1 : 1 ≤ n)
    (e : Fin n → V) (he : Orthonormal ℝ (Sum.elim e (fun j => J (e j)))) :
    J.kahlerForm = ∑ j, exteriorPower.ιMulti ℝ 2 ![e j, J (e j)] := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn1⟩⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ V := by
    rw [hn, Fintype.card_sum, Fintype.card_fin]; ring
  let b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V :=
    (basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis (by simpa using he)
  have hb : ⇑b = Sum.elim e (fun j => J (e j)) := by
    simp [b, Module.Basis.coe_toOrthonormalBasis]
  have hsum := J.sum_ιMulti_apply_eq_two_smul_kahlerForm b
  rw [hb, Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr, J.apply_apply] at hsum
  have hpair (j : Fin n) :
      exteriorPower.ιMulti ℝ 2 ![J (e j), -e j] = exteriorPower.ιMulti ℝ 2 ![e j, J (e j)] := by
    apply exteriorPower.ext_inner_ιMulti_two
    intro u w
    simp only [exteriorPower.inner_ιMulti_two, inner_neg_left]
    ring
  simp_rw [hpair, ← two_smul ℝ] at hsum
  exact (smul_right_injective (M := ⋀[ℝ]^2 V) (show (2 : ℝ) ≠ 0 by norm_num) hsum).symm

/-- Under alternatingFormEquiv, equal exterior-algebra elements in equal degrees give the same
alternating form after casting the argument indices. -/
theorem alternatingFormEquiv_apply_comp_cast_of_coe_eq {p q : ℕ} (h : p = q) (y : ⋀[ℝ]^p V)
    (z : ⋀[ℝ]^q V) (hyz : (y : ExteriorAlgebra ℝ V) = z) (v : Fin q → V) :
    alternatingFormEquiv V p y (v ∘ Fin.cast h) = alternatingFormEquiv V q z v := by
  subst h
  obtain rfl : y = z := Subtype.ext hyz
  rfl

/-- The `m`-th wedge power of the form of a two-vector `x` is the form of an element of `⋀^(2m) V`
equal to `x ^ m` in the exterior algebra. -/
theorem exists_wedgePow_alternatingFormEquiv (x : ⋀[ℝ]^2 V) (m : ℕ) :
    ∃ y : ⋀[ℝ]^(2 * m) V, (y : ExteriorAlgebra ℝ V) = (x : ExteriorAlgebra ℝ V) ^ m ∧
      wedgePow (alternatingFormEquiv V 2 x) m = alternatingFormEquiv V (2 * m) y := by
  induction m with
  | zero =>
    refine ⟨exteriorPower.ιMulti ℝ 0 ![], ?_, ?_⟩
    · simp [ExteriorAlgebra.ιMulti_zero_apply]
    · ext v
      rw [alternatingFormEquiv_ιMulti_apply]
      exact (wedgePow_zero_apply _ v).trans Matrix.det_fin_zero.symm
  | succ m ih =>
    obtain ⟨y, hy, hw⟩ := ih
    refine ⟨exteriorPower.wedge ℝ V (2 * m) 2 y x, ?_, ?_⟩
    · rw [exteriorPower.coe_wedge, hy, pow_succ]
    · rw [wedgePow_succ, hw, ← wedge_def, ← alternatingFormEquiv_wedge]
      rfl

/-- **Kähler wedge powers of a diagonal two-form.** Let ω be the alternating form corresponding
under alternatingFormEquiv to the Kähler two-vector of an orthogonal complex structure J. In a
unitary frame e₁, …, eₙ, J e₁, …, J eₙ of a real inner product space of dimension 2 n ≥ 4, let
a = ∑ⱼ λⱼ eⱼ* ∧ (J eⱼ)*. Then wedgePow ω (n-1) ∧ a = ((n-1)!/n!) (∑ λⱼ) wedgePow ω n,
wedgePow ω (n-2) ∧ a ∧ a = ((n-2)!/n!) ((∑ λⱼ)² - ∑ λⱼ²) wedgePow ω n, and
wedgePow ω n ≠ 0. -/
@[blueprint "unitary_frame_wedge_values"]
theorem unitaryFrame_wedgeValues (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n) (hn2 : 2 ≤ n)
    (e : Fin n → V) (he : Orthonormal ℝ (Sum.elim e (fun j => J (e j))))
    (lam : Fin n → ℝ) (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : ∀ u w, a ![u, w] =
      ∑ j, lam j * (⟪e j, u⟫ * ⟪J (e j), w⟫ - ⟪e j, w⟫ * ⟪J (e j), u⟫)) :
    let ω := alternatingFormEquiv V 2 J.kahlerForm
    (∀ v : Fin (2 * (n - 1) + 2) → V,
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (wedgePow ω (n - 1)) a v =
        ((n - 1).factorial / n.factorial * ∑ j, lam j : ℝ) *
          wedgePow ω n (v ∘ Fin.cast (by omega))) ∧
    (∀ v : Fin (2 * (n - 2) + (2 + 2)) → V,
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (wedgePow ω (n - 2))
          (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            a a) v =
        ((n - 2).factorial / n.factorial * ((∑ j, lam j) ^ 2 - ∑ j, lam j ^ 2) : ℝ) *
          wedgePow ω n (v ∘ Fin.cast (by omega))) ∧
    wedgePow ω n ≠ 0 := by
  intro ω
  classical
  have hn1 : 1 ≤ n := by omega
  -- The exterior-algebra picture: `ω` and `a` are combinations of `sⱼ = eⱼ ∧ J eⱼ`.
  set s : Fin n → ExteriorAlgebra ℝ V := fun j ↦ ExteriorAlgebra.ιMulti ℝ 2 ![e j, J (e j)]
    with hs
  have hcomm : Pairwise (Function.onFun Commute s) := by
    intro i j _
    change s i * s j = s j * s i
    simp only [hs]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, show ((-1 : ℤˣ)) ^ (2 * 2) = 1 by decide,
      one_smul]
  have hsq (j : Fin n) : s j * s j = 0 := by
    simp only [hs, ExteriorAlgebra.ιMulti_mul_ιMulti]
    exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 2) (by rfl)
      (by decide)
  set xω : ⋀[ℝ]^2 V := ∑ j, exteriorPower.ιMulti ℝ 2 ![e j, J (e j)] with hxω
  set xa : ⋀[ℝ]^2 V := ∑ j, lam j • exteriorPower.ιMulti ℝ 2 ![e j, J (e j)] with hxa
  have hxωc : (xω : ExteriorAlgebra ℝ V) = ∑ j, s j := by
    simp [hxω, hs]
  have hxac : (xa : ExteriorAlgebra ℝ V) = ∑ j, lam j • s j := by
    simp [hxa, hs]
  have hωx : ω = alternatingFormEquiv V 2 xω := by
    simp only [ω, kahlerForm_eq_sum_unitaryFrame J hJ hn hn1 e he, hxω]
  have hax : a = alternatingFormEquiv V 2 xa := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [alternatingFormEquiv_apply, hv, ha]
    simp only [hxa, sum_inner, real_inner_smul_left, exteriorPower.inner_ιMulti_two]
  set P := Finset.univ.noncommProd s (hcomm.set_pairwise _) with hP
  have hXn : (∑ j, s j) ^ n = n.factorial • P := by
    simpa using sum_pow_card_of_pairwise_commute_of_mul_self_eq_zero Finset.univ s hcomm
      (fun i _ ↦ hsq i)
  have hfact (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hX1 (j : Fin n) : (∑ i, s i) ^ (n - 1) * s j = (n - 1).factorial • P := by
    simpa using sum_pow_card_pred_mul_of_mul_self_eq_zero s hcomm hsq j
  have hX2 (i j : Fin n) : (∑ k, s k) ^ (n - 2) * (s i * s j) =
      if i = j then 0 else (n - 2).factorial • P := by
    split_ifs with hij
    · rw [hij, hsq, mul_zero]
    · simpa using sum_pow_card_sub_two_mul_mul_of_mul_self_eq_zero s hcomm hsq hij
  obtain ⟨y1, hy1, hw1⟩ := exists_wedgePow_alternatingFormEquiv xω (n - 1)
  obtain ⟨y2, hy2, hw2⟩ := exists_wedgePow_alternatingFormEquiv xω (n - 2)
  obtain ⟨yn, hyn, hwn⟩ := exists_wedgePow_alternatingFormEquiv xω n
  rw [hxωc] at hy1 hy2 hyn
  rw [← hωx] at hw1 hw2 hwn
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [hw1, hwn, hax, ← wedge_def, ← alternatingFormEquiv_wedge]
    rw [← alternatingFormEquiv_apply_comp_cast_of_coe_eq (by omega : 2 * n = 2 * (n - 1) + 2)
      (((n - 1).factorial / n.factorial * ∑ j, lam j : ℝ) • yn) _ ?_ v]
    · rw [LinearEquiv.map_smul]
      rfl
    have e1 : (∑ j, s j) ^ (n - 1) * ∑ j, lam j • s j =
        (∑ j, lam j) • ((n - 1).factorial • P) := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, hX1]
    rw [Submodule.coe_smul, hyn, exteriorPower.coe_wedge, hy1, hxac, hXn, e1,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    field_simp
  · simp only [hw2, hwn, hax, ← wedge_def]
    rw [← alternatingFormEquiv_wedge, ← alternatingFormEquiv_wedge]
    rw [← alternatingFormEquiv_apply_comp_cast_of_coe_eq (by omega : 2 * n = 2 * (n - 2) + (2 + 2))
      (((n - 2).factorial / n.factorial * ((∑ j, lam j) ^ 2 - ∑ j, lam j ^ 2) : ℝ) • yn) _ ?_ v]
    · rw [LinearEquiv.map_smul]
      rfl
    have hsc : ∑ i, ∑ j, (if i = j then (0 : ℝ) else lam i * lam j) =
        (∑ j, lam j) ^ 2 - ∑ j, lam j ^ 2 := by
      have hrow (i : Fin n) : ∑ j, (if i = j then (0 : ℝ) else lam i * lam j) =
          ∑ j, lam i * lam j - lam i ^ 2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero,
          ← Finset.sum_erase_add _ (fun j ↦ lam i * lam j) (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm]
        ring
      simp only [hrow, Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    have e2 : (∑ k, s k) ^ (n - 2) * ((∑ j, lam j • s j) * ∑ j, lam j • s j) =
        (∑ i, ∑ j, (if i = j then (0 : ℝ) else lam i * lam j)) • ((n - 2).factorial • P) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_smul_comm, mul_smul_comm, hX2]
      split_ifs <;> simp
    rw [Submodule.coe_smul, hyn, exteriorPower.coe_wedge, exteriorPower.coe_wedge, hy2, hxac, hXn,
      e2, hsc, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    field_simp
  · intro h
    have hpow := AlmostComplexStructure.norm_kahlerPowerForm hJ (le_of_eq hn.symm)
    change (alternatingFormEquiv V 2 J.kahlerForm).wedgePow n = 0 at h
    rw [J.kahlerPowerForm_def, h, smul_zero, norm_zero] at hpow
    exact zero_ne_one hpow

end HodgeAtoms

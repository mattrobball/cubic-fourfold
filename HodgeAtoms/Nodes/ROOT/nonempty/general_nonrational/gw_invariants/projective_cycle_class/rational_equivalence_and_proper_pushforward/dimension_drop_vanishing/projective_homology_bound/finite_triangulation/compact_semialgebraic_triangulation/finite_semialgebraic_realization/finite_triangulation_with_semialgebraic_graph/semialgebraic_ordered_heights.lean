module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.GenericShear
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

namespace HodgeAtoms

/-- If every zero of a continuous real function is among finitely many heights, any two points
with the same strict and equality comparisons to all heights have the same sign of the function. -/
private theorem sign_eq_of_heights_of_continuous {m : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {a : Fin m → ℝ} (hzero : ∀ t : ℝ, f t = 0 → ∃ i, t = a i)
    {r s : ℝ} (hcmp : ∀ i, (r < a i ↔ s < a i) ∧ (r = a i ↔ s = a i)) :
    SignType.sign (f r) = SignType.sign (f s) := by
  have aux : ∀ {x y : ℝ}, x < y →
      (∀ i, (x < a i ↔ y < a i) ∧ (x = a i ↔ y = a i)) →
      SignType.sign (f x) = SignType.sign (f y) := by
    intro x y hxy hcmp_xy
    have hne : ∀ t ∈ Set.Icc x y, f t ≠ 0 := by
      intro t ht hft
      obtain ⟨i, hi⟩ := hzero t hft
      obtain ⟨hlt, heq⟩ := hcmp_xy i
      obtain ⟨hxt, hty⟩ := Set.mem_Icc.mp ht
      rw [hi] at hxt hty
      by_cases hx : x = a i
      · have hy : y = a i := heq.mp hx
        linarith
      · by_cases hy : y = a i
        · exact hx (heq.mpr hy)
        · have h1 : x < a i := lt_of_le_of_ne hxt hx
          have h2 : ¬ y < a i := not_lt.mpr hty
          exact h2 (hlt.mp h1)
    have hfx : f x ≠ 0 := hne x (Set.left_mem_Icc.mpr hxy.le)
    have hfy : f y ≠ 0 := hne y (Set.right_mem_Icc.mpr hxy.le)
    rcases lt_or_gt_of_ne hfx with hfxneg | hfxpos
    · rcases lt_or_gt_of_ne hfy with hfyneg | hfypos
      · simp [hfxneg, hfyneg]
      · have h0 : (0 : ℝ) ∈ f '' Set.Icc x y :=
          intermediate_value_Icc hxy.le hf.continuousOn ⟨hfxneg.le, hfypos.le⟩
        obtain ⟨t, ht, hft⟩ := h0
        exact (hne t ht hft).elim
    · rcases lt_or_gt_of_ne hfy with hfyneg | hfypos
      · have h0 : (0 : ℝ) ∈ f '' Set.Icc x y :=
          intermediate_value_Icc' hxy.le hf.continuousOn ⟨hfyneg.le, hfxpos.le⟩
        obtain ⟨t, ht, hft⟩ := h0
        exact (hne t ht hft).elim
      · simp [hfxpos, hfypos]
  rcases lt_trichotomy r s with h | h | h
  · exact aux h hcmp
  · rw [h]
  · exact (aux h (fun i => ⟨(hcmp i).1.symm, (hcmp i).2.symm⟩)).symm

/-- There is one nonzero polynomial whose zero heights, in any linear coordinates and for any
finite list of heights containing all its vertical zeros, determine membership in every set of
the finite semialgebraic family on vertical fibres. -/
private theorem exists_nonzero_mvPolynomial_mem_iff_of_forall_eval_eq_zero {n : ℕ}
    (𝓕 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h𝓕 : 𝓕.Finite)
    (hsa : ∀ B ∈ 𝓕, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) :
    ∃ P : MvPolynomial (Fin (n + 1)) ℝ, P ≠ 0 ∧
      ∀ (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (m : ℕ)
        (h : Fin m → (Fin n → ℝ) → ℝ),
        (∀ (y : Fin n → ℝ) (t : ℝ),
          MvPolynomial.eval (u.symm (Fin.cons t y)) P = 0 → ∃ i, t = h i y) →
        ∀ B ∈ 𝓕, ∀ (y : Fin n → ℝ) (r s : ℝ),
          (∀ i, (r < h i y ↔ s < h i y) ∧ (r = h i y ↔ s = h i y)) →
            (Fin.cons r y ∈ u '' (WithLp.toLp 2 ⁻¹' B) ↔
              Fin.cons s y ∈ u '' (WithLp.toLp 2 ⁻¹' B)) := by
  classical
  haveI : Fintype 𝓕 := h𝓕.fintype
  have choice : ∀ B : 𝓕, ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℝ)
      (Φ : (Fin m → SignType) → Prop),
      (WithLp.toLp 2 ⁻¹' B.1) =
        {x | Φ fun i => SignType.sign (MvPolynomial.eval x (p i))} :=
    fun B => (hsa B.1 B.2).exists_eq_setOf_sign_eval
  choose mB pB ΦB hB using choice
  refine ⟨∏ B : 𝓕, ∏ i : Fin (mB B), (if pB B i = 0 then 1 else pB B i), ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro B _
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split_ifs with hi
    · exact one_ne_zero
    · exact hi
  · intro u m h hP B hBmem y r s hcmp
    have hsign : ∀ i, SignType.sign
        (MvPolynomial.eval (u.symm (Fin.cons r y)) (pB ⟨B, hBmem⟩ i)) =
        SignType.sign (MvPolynomial.eval (u.symm (Fin.cons s y)) (pB ⟨B, hBmem⟩ i)) := by
      intro i
      by_cases hp0 : pB ⟨B, hBmem⟩ i = 0
      · simp [hp0]
      · have hcons : Continuous fun t : ℝ => (Fin.cons t y : Fin (n + 1) → ℝ) := by
          refine continuous_pi fun j => ?_
          rcases Fin.eq_zero_or_eq_succ j with hj | ⟨k, hj⟩
          · subst hj
            simp only [Fin.cons_zero]
            exact continuous_id
          · subst hj
            simp only [Fin.cons_succ]
            exact continuous_const
        have hcont : Continuous fun t : ℝ =>
            MvPolynomial.eval (u.symm (Fin.cons t y)) (pB ⟨B, hBmem⟩ i) := by
          refine (MvPolynomial.continuous_eval _).comp ?_
          refine Continuous.comp ?_ hcons
          exact LinearMap.continuous_of_finiteDimensional u.symm.toLinearMap
        have hzero' : ∀ t : ℝ,
            MvPolynomial.eval (u.symm (Fin.cons t y)) (pB ⟨B, hBmem⟩ i) = 0 →
            ∃ j, t = h j y := by
          intro t ht
          apply hP y t
          rw [MvPolynomial.eval_prod]
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨B, hBmem⟩)
          rw [MvPolynomial.eval_prod]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [ite_eq_right hp0]
          exact ht
        exact sign_eq_of_heights_of_continuous hcont hzero' hcmp
    have hmem : ∀ t : ℝ, (Fin.cons t y ∈ u '' (WithLp.toLp 2 ⁻¹' B) ↔
        u.symm (Fin.cons t y) ∈ WithLp.toLp 2 ⁻¹' B) := by
      intro t
      constructor
      · rintro ⟨x, hxS, hx⟩
        have hxt : u.symm (Fin.cons t y) = x := by
          rw [← hx]
          exact u.symm_apply_apply x
        rw [hxt]
        exact hxS
      · intro hx
        exact ⟨u.symm (Fin.cons t y), hx, u.apply_symm_apply _⟩
    rw [hmem r, hmem s, hB ⟨B, hBmem⟩]
    simp only [Set.mem_ofPred_eq]
    rw [show (fun i => SignType.sign
        (MvPolynomial.eval (u.symm (Fin.cons r y)) (pB ⟨B, hBmem⟩ i))) =
        (fun i => SignType.sign
          (MvPolynomial.eval (u.symm (Fin.cons s y)) (pB ⟨B, hBmem⟩ i))) from funext hsign]

/-- In a weakly increasing list, at most `i` entries are strictly below the `i`-th entry. -/
private theorem pairwise_filter_lt_card_le (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) :
    ∀ (i : ℕ) (hi : i < l.length), ((l : Multiset ℝ).filter (· < l[i])).card ≤ i := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
      intro i hi
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
      cases i with
      | zero =>
          have hf0 : ((xs : Multiset ℝ).filter (· < x)) = 0 := by
            apply Multiset.eq_zero_of_forall_notMem
            intro y hy
            rw [Multiset.mem_filter] at hy
            exact not_lt.mpr (hhead y (by exact_mod_cast hy.1)) hy.2
          simp only [List.getElem_cons_zero]
          show ((x ::ₘ (xs : Multiset ℝ)).filter (· < x)).card ≤ 0
          rw [Multiset.filter_cons, if_neg (lt_irrefl x), hf0]; simp
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          have hih := ih htail i hi'
          simp only [List.getElem_cons_succ]
          show ((x ::ₘ (xs : Multiset ℝ)).filter (· < xs[i])).card ≤ i + 1
          by_cases hx : x < xs[i]
          · rw [Multiset.filter_cons, if_pos hx, Multiset.card_add, Multiset.card_singleton];
              omega
          · rw [Multiset.filter_cons, if_neg hx]; simp only [zero_add]; omega

/-- In a weakly increasing list, at least `i + 1` entries are at most the `i`-th entry. -/
private theorem pairwise_le_filter_card_le (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) :
    ∀ (i : ℕ) (hi : i < l.length), i + 1 ≤ ((l : Multiset ℝ).filter (· ≤ l[i])).card := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
      intro i hi
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          have hih := ih htail i hi'
          have hx : x ≤ xs[i] := hhead xs[i] (List.getElem_mem hi')
          simp only [List.getElem_cons_succ]
          show i + 1 + 1 ≤ ((x ::ₘ (xs : Multiset ℝ)).filter (· ≤ xs[i])).card
          rw [Multiset.filter_cons, if_pos hx, Multiset.card_add, Multiset.card_singleton];
            omega

/-- Matching complex numbers within `ε` transfers a bound on real parts to a strict bound. -/
private theorem rel_card_filter_le {A B : Multiset ℂ} {ε : ℝ}
    (hRel : Multiset.Rel (fun z w => ‖z - w‖ < ε) A B) {t s : ℝ}
    (hts : ∀ z w : ℂ, ‖z - w‖ < ε → z.re ≤ t → w.re < s) :
    (A.filter (fun z => z.re ≤ t)).card ≤ (B.filter (fun z => z.re < s)).card := by
  induction hRel with
  | zero => simp
  | cons hab hrel =>
      rename_i a b s₁ s₂ ih
      by_cases hp : a.re ≤ t
      · have hq : b.re < s := hts a b hab hp
        rw [Multiset.filter_cons_of_pos s₁ hp, Multiset.filter_cons_of_pos s₂ hq,
          Multiset.card_cons, Multiset.card_cons]
        omega
      · by_cases hq : b.re < s
        · rw [Multiset.filter_cons_of_neg s₁ hp, Multiset.filter_cons_of_pos s₂ hq,
            Multiset.card_cons]
          omega
        · rw [Multiset.filter_cons_of_neg s₁ hp, Multiset.filter_cons_of_neg s₂ hq]; exact ih

/-- The real and imaginary parts of a complex multivariate polynomial evaluated at a real
point are given by real polynomials. -/
private theorem exists_eval_re_im {σ : Type*} (P : MvPolynomial σ ℂ) :
    ∃ pr pi : MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      MvPolynomial.eval (fun i => (x i : ℂ)) P =
        ⟨MvPolynomial.eval x pr, MvPolynomial.eval x pi⟩ := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a.re, MvPolynomial.C a.im, fun x => by simp⟩
  | add p q ihp ihq =>
      obtain ⟨pr1, pi1, h1⟩ := ihp
      obtain ⟨pr2, pi2, h2⟩ := ihq
      refine ⟨pr1 + pr2, pi1 + pi2, fun x => ?_⟩
      simp only [MvPolynomial.eval_add, h1 x, h2 x]
      apply Complex.ext <;> simp
  | mul_X p i ih =>
      obtain ⟨pr, pi, h⟩ := ih
      refine ⟨pr * MvPolynomial.X i, pi * MvPolynomial.X i, fun x => ?_⟩
      simp [h x, Complex.ext_iff]

/-- In suitable linear coordinates, comparisons with finitely many globally ordered continuous
semialgebraic heights determine membership on every vertical fibre. -/
@[blueprint "semialgebraic_ordered_heights"]
theorem exists_semialgebraic_ordered_heights {n : ℕ}
    (𝓕 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h𝓕 : 𝓕.Finite)
    (hsa : ∀ B ∈ 𝓕, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) :
    ∃ (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (m : ℕ) (h : Fin m → (Fin n → ℝ) → ℝ),
      (∀ i, Continuous (h i)) ∧
      (∀ i, TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)}) ∧
      (∀ y, Monotone fun i => h i y) ∧
      ∀ B ∈ 𝓕, ∀ (y : Fin n → ℝ) (r s : ℝ),
        (∀ i, (r < h i y ↔ s < h i y) ∧ (r = h i y ↔ s = h i y)) →
          (Fin.cons r y ∈ u '' (WithLp.toLp 2 ⁻¹' B) ↔
            Fin.cons s y ∈ u '' (WithLp.toLp 2 ⁻¹' B)) := by
  classical
  obtain ⟨P, hPne, hP⟩ := exists_nonzero_mvPolynomial_mem_iff_of_forall_eval_eq_zero 𝓕 h𝓕 hsa
  have hdense := TauCeti.dense_setOf_forall_eval_insertNth_homogeneousComponent_ne_zero
    (p := fun _ : Unit => P) (0 : Fin (n + 1))
  obtain ⟨a, ha⟩ := hdense.nonempty
  have haP : MvPolynomial.eval ((0 : Fin (n + 1)).insertNth 1 a)
      (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0 := ha () hPne
  set d := P.totalDegree with hddef
  set L := MvPolynomial.eval ((0 : Fin (n + 1)).insertNth 1 a)
    (MvPolynomial.homogeneousComponent d P) with hLdef
  have hL : L ≠ 0 := haP
  set Q := MvPolynomial.shearToPolynomial (0 : Fin (n + 1)) a P with hQdef
  have hQdeg : Q.natDegree = d :=
    MvPolynomial.natDegree_shearToPolynomial_eq_of_eval_ne_zero P 0 a haP
  have hQcoeff : Q.coeff d = MvPolynomial.C L :=
    MvPolynomial.coeff_shearToPolynomial_totalDegree P 0 a
  set F : (Fin n → ℝ) → Polynomial ℝ :=
    fun y => Q.map (↑(MvPolynomial.aeval (R := ℝ) y)) with hFdef
  have hFcoeff : ∀ (y : Fin n → ℝ) (k : ℕ), (F y).coeff k = MvPolynomial.eval y (Q.coeff k) := by
    intro y k
    simp [hFdef]
  have hFdeg : ∀ y, (F y).natDegree = d := by
    intro y
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hk' : Q.natDegree < k := by rw [hQdeg]; exact hk
      simp [hFcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk']
    · simp [hFcoeff, hQcoeff, hL]
  have hFeval : ∀ (y : Fin n → ℝ) (t : ℝ),
      (F y).eval t = MvPolynomial.eval ((0 : Fin (n + 1)).insertNth t (y + t • a)) P := by
    intro y t
    have h1 := MvPolynomial.eval₂_aeval_shearToPolynomial P (0 : Fin (n + 1)) a y t
    simp only [hFdef, hQdef, Polynomial.eval_map]
    rw [h1]
    simp only [MvPolynomial.aeval_eq_eval]
    congr 2
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  set G : (Fin n → ℝ) → Polynomial ℝ := fun y => Polynomial.C L⁻¹ * F y with hGdef
  have hGdeg : ∀ y, (G y).natDegree = d := by
    intro y
    simp [hGdef, Polynomial.natDegree_C_mul (inv_ne_zero hL), hFdeg]
  have hGmonic : ∀ y, (G y).Monic := by
    intro y
    show (G y).leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hGdeg y]
    simp [hGdef, Polynomial.coeff_C_mul, hFcoeff, hQcoeff, inv_mul_cancel₀ hL]
  set H : (Fin n → ℝ) → Polynomial ℂ := fun y => (G y).map (algebraMap ℝ ℂ) with hHdef
  have hHmonic : ∀ y, (H y).Monic := fun y => (hGmonic y).map _
  have hHdeg : ∀ y, (H y).natDegree = d := by
    intro y
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · calc (H y).natDegree ≤ (G y).natDegree := Polynomial.natDegree_map_le
        _ = d := hGdeg y
    · have h1 : (H y).coeff d = 1 := by
        simp [hHdef, hGdef, Polynomial.coeff_map, Polynomial.coeff_C_mul, hFcoeff, hQcoeff]
        exact inv_mul_cancel₀ (by exact_mod_cast hL)
      rw [h1]; exact one_ne_zero
  have hHcoeff : ∀ (y : Fin n → ℝ) (k : ℕ),
      (H y).coeff k = ((L⁻¹ * MvPolynomial.eval y (Q.coeff k) : ℝ) : ℂ) := by
    intro y k
    simp [hHdef, hGdef, Polynomial.coeff_map, Polynomial.coeff_C_mul, hFcoeff]
  have hHcoeffCont : ∀ k, Continuous (fun y => (H y).coeff k) := by
    intro k
    have heq : (fun y => (H y).coeff k) =
        fun y => ((L⁻¹ * MvPolynomial.eval y (Q.coeff k) : ℝ) : ℂ) :=
      funext fun y => hHcoeff y k
    rw [heq]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (MvPolynomial.continuous_eval _))
  have hHrootsCard : ∀ y, (H y).roots.card = d := by
    intro y
    rw [IsAlgClosed.card_roots_eq_natDegree, hHdeg]
  set Slist : (Fin n → ℝ) → List ℝ :=
    fun y => ((H y).roots.map Complex.re).sort (· ≤ ·) with hSdef
  have hSlen : ∀ y, (Slist y).length = d := by
    intro y
    simp [hSdef, Multiset.length_sort, hHrootsCard]
  have hSpair : ∀ y, (Slist y).Pairwise (· ≤ ·) := fun y => Multiset.pairwise_sort _ _
  have hScoe : ∀ y, ((Slist y) : Multiset ℝ) = (H y).roots.map Complex.re :=
    fun y => Multiset.sort_eq _ _
  set hgt : Fin d → (Fin n → ℝ) → ℝ := fun i y => (Slist y).getD i.val 0 with hhdef
  set u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun z => (0 : Fin (n + 1)).insertNth (z 0) (Fin.tail z - z 0 • a)
      map_add' := by
        intro x y
        ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
          simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, Fin.tail_def,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
      map_smul' := by
        intro c x
        ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
          simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, Fin.tail_def,
            Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply] <;> ring
      invFun := fun z => (0 : Fin (n + 1)).insertNth (z 0) (Fin.tail z + z 0 • a)
      left_inv := by
        intro z
        ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
          simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, Fin.tail_def,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
      right_inv := by
        intro z
        ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
          simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, Fin.tail_def,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring } with hudef
  have hu_symm : ∀ (t : ℝ) (y : Fin n → ℝ),
      u.symm (Fin.cons t y) = (0 : Fin (n + 1)).insertNth t (y + t • a) := by
    intro t y
    have h0 : u.symm (Fin.cons t y) =
        (0 : Fin (n + 1)).insertNth ((Fin.cons t y : Fin (n + 1) → ℝ) 0)
          (Fin.tail (Fin.cons t y : Fin (n + 1) → ℝ) +
            (Fin.cons t y : Fin (n + 1) → ℝ) 0 • a) := rfl
    rw [h0]
    simp [Fin.insertNth_zero']
  have hzero : ∀ (y : Fin n → ℝ) (t : ℝ),
      MvPolynomial.eval (u.symm (Fin.cons t y)) P = 0 → ∃ i, t = hgt i y := by
    intro y t ht
    rw [hu_symm, ← hFeval] at ht
    have hrootC : (H y).IsRoot (t : ℂ) := by
      have h1 : (G y).eval t = 0 := by simp [hGdef, ht]
      have h2 : (H y).eval (t : ℂ) = (((G y).eval t : ℝ) : ℂ) := by
        simp only [hHdef, Polynomial.eval_map]
        exact Polynomial.eval₂_at_apply _ _
      rw [Polynomial.IsRoot.def, h2, h1]; simp
    have hmem : (t : ℂ) ∈ (H y).roots :=
      (Polynomial.mem_roots (hHmonic y).ne_zero).mpr hrootC
    have hmemR : t ∈ Slist y := by
      rw [← Multiset.mem_coe, hScoe]
      exact Multiset.mem_map.mpr ⟨(t : ℂ), hmem, by simp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemR
    refine ⟨⟨i.val, by have h1 := i.isLt; have h2 := hSlen y; omega⟩, ?_⟩
    have h2 : (Slist y).getD i.val 0 = t := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      simpa using hi
    exact h2.symm
  refine ⟨u, d, hgt, ?_, ?_, ?_, ?_⟩
  · -- GOAL_CONT
    intro i
    rw [continuous_iff_continuousAt]
    intro y0
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hev := Polynomial.eventually_rel_roots_norm_sub_lt (F := H) (d := d) (x₀ := y0)
      (fun k _ => (hHcoeffCont k).continuousAt)
      (Filter.Eventually.of_forall fun y => by
        rw [Polynomial.degree_eq_natDegree (hHmonic y).ne_zero, hHdeg y]) hε
    filter_upwards [hev] with y hRel
    have hget : ∀ z : Fin n → ℝ, hgt i z = (Slist z)[i.val]'(by rw [hSlen z]; exact i.isLt) := by
      intro z
      simp only [hhdef]
      rw [List.getD_eq_getElem _ _ (by rw [hSlen z]; exact i.isLt)]
    have hconv : ∀ (z : Fin n → ℝ) (q : ℝ → Prop) [DecidablePred q],
        ((Slist z : Multiset ℝ).filter q).card =
          ((H z).roots.filter (fun w => q w.re)).card := by
      intro z q _
      rw [hScoe, Multiset.filter_map, Multiset.card_map]
      rfl
    have htrans : ∀ {z w : ℂ} {t : ℝ}, ‖z - w‖ < ε → z.re ≤ t → w.re < t + ε := by
      intro z w t hzw hz
      have h1 := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re, norm_sub_rev] at h1
      have h2 : w.re - z.re ≤ ‖z - w‖ := le_trans (le_abs_self _) h1
      linarith
    have hB2 : ∀ z : Fin n → ℝ,
        i.val + 1 ≤ ((H z).roots.filter (fun w => w.re ≤ hgt i z)).card := by
      intro z
      have h1 := pairwise_le_filter_card_le (Slist z) (hSpair z) i.val
        (by rw [hSlen z]; exact i.isLt)
      rw [← hget z, hconv] at h1
      exact h1
    have hB1 : ∀ z : Fin n → ℝ,
        ((H z).roots.filter (fun w => w.re < hgt i z)).card ≤ i.val := by
      intro z
      have h1 := pairwise_filter_lt_card_le (Slist z) (hSpair z) i.val
        (by rw [hSlen z]; exact i.isLt)
      rw [← hget z, hconv] at h1
      exact h1
    have hlt1 : hgt i y < hgt i y0 + ε := by
      by_contra hge
      push_neg at hge
      have hstep := rel_card_filter_le hRel (t := hgt i y0) (s := hgt i y0 + ε)
        (fun z w hzw hz => htrans hzw hz)
      have hmono : ((H y).roots.filter (fun w => w.re < hgt i y0 + ε)).card ≤
          ((H y).roots.filter (fun w => w.re < hgt i y)).card := by
        apply Multiset.card_le_card
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with hp hq hq
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le hp hge) hq
        · simp
        · simp
      have h2 := hB2 y0
      have h1 := hB1 y
      omega
    have hRelSymm : Multiset.Rel (fun z w => ‖z - w‖ < ε) (H y).roots (H y0).roots := by
      have hsymm : ∀ {A B : Multiset ℂ},
          Multiset.Rel (fun z w => ‖z - w‖ < ε) A B →
            Multiset.Rel (fun z w => ‖z - w‖ < ε) B A := by
        intro A B h
        induction h with
        | zero => exact Multiset.Rel.zero
        | cons hab hrel =>
            rename_i a b s₁ s₂ ih
            exact Multiset.Rel.cons (by rwa [norm_sub_rev]) ih
      exact hsymm hRel
    have hlt2 : hgt i y0 < hgt i y + ε := by
      by_contra hge
      push_neg at hge
      have hstep := rel_card_filter_le hRelSymm (t := hgt i y) (s := hgt i y + ε)
        (fun z w hzw hz => htrans hzw hz)
      have hmono : ((H y0).roots.filter (fun w => w.re < hgt i y + ε)).card ≤
          ((H y0).roots.filter (fun w => w.re < hgt i y0)).card := by
        apply Multiset.card_le_card
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with hp hq hq
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le hp hge) hq
        · simp
        · simp
      have h2 := hB2 y
      have h1 := hB1 y0
      omega
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · -- GOAL_GRAPH
    intro i
    set Zp : Fin d → MvPolynomial (Fin ((d + d) + (n + 1))) ℂ := fun j =>
      MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j)) +
        MvPolynomial.C Complex.I * MvPolynomial.X (Fin.castAdd (n + 1) (Fin.natAdd d j))
      with hZpdef
    set E : ℕ → MvPolynomial (Fin ((d + d) + (n + 1))) ℂ := fun k =>
      (∏ j, (Polynomial.X - Polynomial.C (Zp j))).coeff k with hEdef
    choose pr pi hprpi using fun k => exists_eval_re_im (E k)
    set Sset : Set (Fin ((d + d) + (n + 1)) → ℝ) := {w |
      (∀ k ∈ Finset.range (d + 1),
        MvPolynomial.eval w (pr k) =
            MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
              MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ) (Q.coeff k)) ∧
          MvPolynomial.eval w (pi k) = 0) ∧
        (∀ j l : Fin d, j ≤ l →
          MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
            MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))) ∧
        MvPolynomial.eval w (MvPolynomial.X (Fin.natAdd (d + d) 0)) =
          MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d i)))} with hSsetdef
    have hSA : TauCeti.IsSemialgebraic Sset := by
      have h1 : TauCeti.IsSemialgebraic {w : Fin ((d + d) + (n + 1)) → ℝ |
          ∀ k ∈ Finset.range (d + 1),
            MvPolynomial.eval w (pr k) =
                MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                  MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ) (Q.coeff k)) ∧
              MvPolynomial.eval w (pi k) = 0} := by
        have heq : {w : Fin ((d + d) + (n + 1)) → ℝ |
            ∀ k ∈ Finset.range (d + 1),
              MvPolynomial.eval w (pr k) =
                  MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                    MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ) (Q.coeff k)) ∧
                MvPolynomial.eval w (pi k) = 0} =
            ⋂ k ∈ (Finset.range (d + 1) : Set ℕ),
              ({w | MvPolynomial.eval w (pr k) =
                  MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                    MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ) (Q.coeff k))} ∩
                {w | MvPolynomial.eval w (pi k) = 0}) := by
          ext w
          simp [Set.mem_iInter]
        rw [heq]
        apply TauCeti.IsSemialgebraic.biInter (Finset.finite_toSet _)
        intro k _
        exact (TauCeti.isSemialgebraic_eval_eq _ _).inter
          (TauCeti.isSemialgebraic_eval_eq_zero _)
      have h2 : TauCeti.IsSemialgebraic {w : Fin ((d + d) + (n + 1)) → ℝ |
          ∀ j l : Fin d, j ≤ l →
            MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} := by
        have heq : {w : Fin ((d + d) + (n + 1)) → ℝ |
            ∀ j l : Fin d, j ≤ l →
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} =
            ⋂ j : Fin d, ⋂ l : Fin d,
              {w | j ≤ l →
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                  MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} := by
          ext w
          simp [Set.mem_iInter]
        rw [heq, ← Set.biInter_univ]
        apply TauCeti.IsSemialgebraic.biInter (Set.finite_univ)
        intro j _
        rw [← Set.biInter_univ]
        apply TauCeti.IsSemialgebraic.biInter (Set.finite_univ)
        intro l _
        by_cases hjl : j ≤ l
        · have heq2 : {w : Fin ((d + d) + (n + 1)) → ℝ | j ≤ l →
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} =
              {w | MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} := by
            ext w
            simp [hjl]
          rw [heq2]
          exact TauCeti.isSemialgebraic_eval_le _ _
        · have heq2 : {w : Fin ((d + d) + (n + 1)) → ℝ | j ≤ l →
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} =
              Set.univ := by
            ext w
            simp [hjl]
          rw [heq2]
          exact TauCeti.isSemialgebraic_univ
      have h3 : TauCeti.IsSemialgebraic {w : Fin ((d + d) + (n + 1)) → ℝ |
          MvPolynomial.eval w (MvPolynomial.X (Fin.natAdd (d + d) 0)) =
            MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d i)))} :=
        TauCeti.isSemialgebraic_eval_eq _ _
      have heqS : Sset = {w : Fin ((d + d) + (n + 1)) → ℝ |
          ∀ k ∈ Finset.range (d + 1),
            MvPolynomial.eval w (pr k) =
                MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                  MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ) (Q.coeff k)) ∧
              MvPolynomial.eval w (pi k) = 0} ∩
          {w : Fin ((d + d) + (n + 1)) → ℝ |
            ∀ j l : Fin d, j ≤ l →
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d j))) ≤
                MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d l)))} ∩
          {w : Fin ((d + d) + (n + 1)) → ℝ |
            MvPolynomial.eval w (MvPolynomial.X (Fin.natAdd (d + d) 0)) =
              MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd (n + 1) (Fin.castAdd d i)))} := by
        ext w
        simp [hSsetdef, and_assoc]
      rw [heqS]
      exact (h1.inter h2).inter h3
    have hEcoff : ∀ (w : Fin ((d + d) + (n + 1)) → ℝ) (k : ℕ),
        MvPolynomial.eval (fun i => ((w i : ℝ) : ℂ)) (E k) =
          (∏ j, (Polynomial.X - Polynomial.C
            (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
              w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k := by
      intro w k
      simp only [hEdef]
      rw [← Polynomial.coeff_map, Polynomial.map_prod]
      congr 2
      apply Finset.prod_congr rfl
      intro j _
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      simp [hZpdef, Complex.ext_iff]
    have hprojEq : (fun w => w ∘ Fin.natAdd (d + d)) '' Sset =
        {z : Fin (n + 1) → ℝ | z 0 = hgt i (Fin.tail z)} := by
      ext z
      constructor
      · -- GRAPH_FWD
        rintro ⟨w, hwS, hwz⟩
        simp only [hSsetdef, Set.mem_setOf_eq] at hwS
        obtain ⟨hcoeff, hsort, ht⟩ := hwS
        set y0 := Fin.tail z with hy0def
        show z 0 = hgt i y0
        have hy0w : (fun j => w (Fin.natAdd (d + d) j.succ)) = y0 := by
          funext j
          show w (Fin.natAdd (d + d) j.succ) = Fin.tail z j
          simp only [Fin.tail_def]
          exact congrFun hwz j.succ
        have hprodEq : (∏ j, (Polynomial.X - Polynomial.C
            (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
              w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))) = H y0 := by
          apply Polynomial.ext
          intro k
          by_cases hk : k ≤ d
          · have hk' : k ∈ Finset.range (d + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
            obtain ⟨hre, him⟩ := hcoeff k hk'
            have e1 := hprpi k w
            have e2 := hEcoff w k
            have hre2 : ((∏ j, (Polynomial.X - Polynomial.C
                (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                  w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k).re =
                ((H y0).coeff k).re := by
              calc ((∏ j, (Polynomial.X - Polynomial.C
                    (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                      w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k).re =
                    MvPolynomial.eval w (pr k) := by rw [← e2, e1]
                _ = MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                    MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ)
                      (Q.coeff k)) := hre
                _ = L⁻¹ * MvPolynomial.eval y0 (Q.coeff k) := by
                    simp [MvPolynomial.eval_rename, Function.comp_def, hy0w]
                _ = ((H y0).coeff k).re := by rw [hHcoeff]; simp
            have him2 : ((∏ j, (Polynomial.X - Polynomial.C
                (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                  w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k).im =
                ((H y0).coeff k).im := by
              calc ((∏ j, (Polynomial.X - Polynomial.C
                    (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                      w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k).im =
                    MvPolynomial.eval w (pi k) := by rw [← e2, e1]
                _ = 0 := him
                _ = ((H y0).coeff k).im := by rw [hHcoeff]; simp
            exact Complex.ext hre2 him2
          · push_neg at hk
            have hdegP : (∏ j, (Polynomial.X - Polynomial.C
                (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                  w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).natDegree = d := by
              have hcard : (∏ j, (Polynomial.X - Polynomial.C
                  (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                    w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).roots.card = d := by
                simp [Polynomial.roots_prod_X_sub_C_map]
              exact IsAlgClosed.card_roots_eq_natDegree.symm.trans hcard
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdegP]; exact hk),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hHdeg]; exact hk)]
        have hsorted : Slist y0 =
            List.ofFn (fun j => w (Fin.castAdd (n + 1) (Fin.castAdd d j))) := by
          refine List.Perm.eq_of_pairwise' (hSpair y0) ?_ ?_
          · rw [List.pairwise_ofFn]
            intro a b hab
            have hle := hsort a b hab.le
            simpa using hle
          · rw [← Multiset.coe_eq_coe, hScoe, ← hprodEq, Polynomial.roots_prod_X_sub_C_map,
              Multiset.map_map, Fin.univ_val_map]
            congr 2
        have ht' : w (Fin.natAdd (d + d) 0) =
            w (Fin.castAdd (n + 1) (Fin.castAdd d i)) := by simpa using ht
        have hz0 : z 0 = w (Fin.natAdd (d + d) 0) := (congrFun hwz 0).symm
        have hgi : hgt i y0 = w (Fin.castAdd (n + 1) (Fin.castAdd d i)) := by
          simp only [hhdef]
          rw [hsorted, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt)]
          simp
        rw [hz0, ht', hgi]
      · -- GRAPH_BWD
        intro hz
        set y0 := Fin.tail z with hy0def
        have hz0 : z 0 = hgt i y0 := hz
        haveI : IsTrans ℂ (fun x y : ℂ => x.re < y.re ∨ x.re = y.re ∧ x.im ≤ y.im) :=
          ⟨fun a b c hab hbc => by
            rcases hab with h | ⟨h, hi⟩ <;> rcases hbc with h' | ⟨h', hi'⟩
            · exact Or.inl (lt_trans h h')
            · exact Or.inl (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨by linarith, by linarith⟩⟩
        haveI : Std.Antisymm (fun x y : ℂ => x.re < y.re ∨ x.re = y.re ∧ x.im ≤ y.im) :=
          ⟨fun a b hab hba => by
            have hre : a.re = b.re := by
              rcases hab with h | ⟨h, -⟩ <;> rcases hba with h' | ⟨h', -⟩ <;> linarith
            have him : a.im = b.im := by
              rcases hab with h | ⟨h, hi⟩ <;> rcases hba with h' | ⟨h', hi'⟩ <;> linarith
            exact Complex.ext hre him⟩
        haveI : Std.Total (fun x y : ℂ => x.re < y.re ∨ x.re = y.re ∧ x.im ≤ y.im) :=
          ⟨fun a b => by
            rcases lt_trichotomy a.re b.re with h | h | h
            · exact Or.inl (Or.inl h)
            · rcases le_total a.im b.im with hi | hi
              · exact Or.inl (Or.inr ⟨h, hi⟩)
              · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
            · exact Or.inr (Or.inl h)⟩
        set Lc := (H y0).roots.sort
          (fun x y : ℂ => x.re < y.re ∨ x.re = y.re ∧ x.im ≤ y.im) with hLcdef
        have hLcCoe : ((Lc : Multiset ℂ)) = (H y0).roots := Multiset.sort_eq _ _
        have hLcLen : Lc.length = d := by simp [hLcdef, Multiset.length_sort, hHrootsCard]
        have hLcPair : Lc.Pairwise
            (fun x y : ℂ => x.re < y.re ∨ x.re = y.re ∧ x.im ≤ y.im) :=
          Multiset.pairwise_sort _ _
        set zj : Fin d → ℂ := fun j => Lc.getD j.val 0 with hzjdef
        set uj : Fin d → ℝ := fun j => (zj j).re with hujdef
        set vj : Fin d → ℝ := fun j => (zj j).im with hvjdef
        have hzjget : ∀ j : Fin d, zj j = Lc[j.val]'(by rw [hLcLen]; exact j.isLt) := by
          intro j
          simp only [hzjdef]
          rw [List.getD_eq_getElem _ _ (by rw [hLcLen]; exact j.isLt)]
        have hSortRe : Slist y0 = Lc.map Complex.re := by
          refine List.Perm.eq_of_pairwise' (hSpair y0) ?_ ?_
          · exact List.Pairwise.map Complex.re
              (fun a b hab => by rcases hab with h | ⟨h, -⟩ <;> simp [h.le]) hLcPair
          · rw [← Multiset.coe_eq_coe, hScoe, ← hLcCoe]
            rfl
        have hle : ∀ {j l : Fin d}, j ≤ l → (zj j).re ≤ (zj l).re := by
          intro j l hjl
          rcases lt_or_eq_of_le hjl with hlt | heq
          · have hr := List.Pairwise.rel_getElem_of_lt (l := Lc) (i := j.val) (j := l.val)
              (by rw [hLcLen]; exact j.isLt) (by rw [hLcLen]; exact l.isLt) hLcPair hlt
            rw [hzjget j, hzjget l]
            rcases hr with h | ⟨h, -⟩
            · exact h.le
            · exact h.le
          · subst heq
            exact le_rfl
        have hprodEq2 : (∏ j, (Polynomial.X - Polynomial.C (zj j))) = H y0 := by
          have hrootsEq : (H y0).roots = Finset.univ.val.map zj := by
            rw [← hLcCoe, Fin.univ_val_map]
            congr 1
            apply List.ext_getElem
            · simp [hLcLen]
            · intro t ht1 ht2
              simp only [List.getElem_ofFn, hzjdef]
              rw [List.getD_eq_getElem _ _ ht1]
          rw [Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _) (hHmonic y0),
            hrootsEq]
          simp only [Multiset.map_map]
          show ((Finset.univ.val.map fun j => Polynomial.X - Polynomial.C (zj j)).prod) = _
          rw [Fin.univ_val_map]
          congr
          apply List.ext_getElem
          · simp
          · intro t ht1 ht2
            simp
        set w : Fin ((d + d) + (n + 1)) → ℝ :=
          Fin.addCases (motive := fun _ => ℝ) (Fin.addCases uj vj) (Fin.cons (z 0) y0) with hwdef
        have hevalu : ∀ j, w (Fin.castAdd (n + 1) (Fin.castAdd d j)) = uj j := by
          intro j
          simp only [hwdef, Fin.addCases_left]
        have hevalv : ∀ j, w (Fin.castAdd (n + 1) (Fin.natAdd d j)) = vj j := by
          intro j
          simp only [hwdef, Fin.addCases_left, Fin.addCases_right]
        have hevalt : w (Fin.natAdd (d + d) 0) = z 0 := by simp [hwdef, Fin.addCases_right]
        have hwy : ∀ j, w (Fin.natAdd (d + d) j.succ) = y0 j := by
          intro j
          simp [hwdef, Fin.addCases_right]
        have hwπ : w ∘ Fin.natAdd (d + d) = z := by
          funext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · simp [hwdef, Fin.addCases_right]
          · simp [hwdef, Fin.addCases_right, hy0def, Fin.tail_def]
        refine ⟨w, ?_, hwπ⟩
        simp only [hSsetdef, Set.mem_setOf_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro k hk
          have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hEc : MvPolynomial.eval (fun i => ((w i : ℝ) : ℂ)) (E k) =
              (H y0).coeff k := by
            calc MvPolynomial.eval (fun i => ((w i : ℝ) : ℂ)) (E k) =
                    (∏ j, (Polynomial.X - Polynomial.C
                      (⟨w (Fin.castAdd (n + 1) (Fin.castAdd d j)),
                        w (Fin.castAdd (n + 1) (Fin.natAdd d j))⟩ : ℂ))).coeff k :=
                  hEcoff w k
              _ = (∏ j, (Polynomial.X - Polynomial.C (zj j))).coeff k := by
                  apply congrArg (fun p : Polynomial ℂ => p.coeff k)
                  apply Finset.prod_congr rfl
                  intro j _
                  rw [hevalu, hevalv]
              _ = (H y0).coeff k := by rw [hprodEq2]
          constructor
          · calc MvPolynomial.eval w (pr k) = ((H y0).coeff k).re := by
                  have e1 := hprpi k w
                  rw [← hEc, e1]
              _ = L⁻¹ * MvPolynomial.eval y0 (Q.coeff k) := by rw [hHcoeff]; simp
              _ = MvPolynomial.eval w (MvPolynomial.C L⁻¹ *
                    MvPolynomial.rename (fun j => Fin.natAdd (d + d) j.succ)
                      (Q.coeff k)) := by
                    simp [MvPolynomial.eval_rename, Function.comp_def, hwy]
          · calc MvPolynomial.eval w (pi k) = ((H y0).coeff k).im := by
                  have e1 := hprpi k w
                  rw [← hEc, e1]
              _ = 0 := by rw [hHcoeff]; simp
        · intro j l hjl
          simp only [MvPolynomial.eval_X]
          rw [hevalu, hevalu]
          exact hle hjl
        · simp only [MvPolynomial.eval_X]
          rw [hevalt, hevalu, hz0]
          simp only [hhdef, hSortRe]
          have hgm : (Lc.map Complex.re).getD i.val 0 = (Lc.getD i.val 0).re := by
            have h := List.getD_map (f := Complex.re) (d := (0 : ℂ)) (l := Lc) (n := i.val)
            simpa using h
          rw [hgm]
    rw [← hprojEq]
    letI := FirstOrder.Ring.compatibleRingOfRing ℝ
    letI := FirstOrder.Language.orderStructure ℝ
    exact (hSA.definable.image_comp _).isSemialgebraic
  · -- GOAL_MONO
    intro y i j hij
    show hgt i y ≤ hgt j y
    simp only [hhdef]
    rw [List.getD_eq_getElem _ _ (by rw [hSlen y]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [hSlen y]; exact j.isLt)]
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact List.Pairwise.rel_getElem_of_lt (by rw [hSlen y]; exact i.isLt)
        (by rw [hSlen y]; exact j.isLt) (hSpair y) hlt
    · rw [heq]
  · exact hP u d hgt hzero

end HodgeAtoms

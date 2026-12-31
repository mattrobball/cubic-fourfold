module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic

public section

open scoped DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

set_option autoImplicit false

/-- Every element of a graded Laurent completion is a finite sum of homogeneous elements, and the
coefficients of the component of degree `n` are the coefficients of the element whose monomial has
degree `n`. -/
theorem laurent_exists_components {K0 : Type} [CommRing K0] [Algebra ℂ K0] {degA : ℤ}
    {G : ℤ → Submodule ℂ K0} (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (x : K0) :
    ∃ (s : Finset ℤ) (c : ℤ → K0), (∀ n, c n ∈ G n) ∧ ∑ n ∈ s, c n = x ∧
      ∀ n z k, p.coefficient z k (c n) =
        if 2 * (z : ℤ) + k * degA = n then p.coefficient z k x else 0 := by
  classical
  let D : DirectSum.Decomposition G := p.isInternal.chooseDecomposition
  let c : ℤ → K0 := fun n => (DirectSum.decompose G x n : K0)
  have hc : ∀ n, c n ∈ G n := fun n => (DirectSum.decompose G x n).2
  have hsum : ∑ n ∈ (DirectSum.decompose G x).support, c n = x :=
    DirectSum.sum_support_decompose G x
  refine ⟨_, c, hc, hsum, fun n z k => ?_⟩
  have hzero : ∀ m, 2 * (z : ℤ) + k * degA ≠ m → p.coefficient z k (c m) = 0 := by
    intro m hm
    by_contra hne
    exact hm (coeff_degree_gen p p.coefficient rfl (hc m) hne)
  split_ifs with h
  · have e := congrArg (p.coefficient z k) hsum
    rw [map_sum, Finset.sum_eq_single n (fun m _ hm => hzero m (h.trans_ne hm.symm))
      (fun hn => by
        have h0 : c n = 0 := by
          have := DFinsupp.notMem_support_iff.1 hn
          change ((DirectSum.decompose G x n : G n) : K0) = 0
          rw [this]
          rfl
        rw [h0, map_zero])] at e
    exact e
  · exact hzero n h

/-- The subring of the elements of a graded Laurent completion without negative powers of the
variable carries the grading by the degree and the parity, all of its elements being even. -/
theorem exists_plus_grading {K0 : Type} [CommRing K0] [Algebra ℂ K0] {degA : ℤ}
    {G : ℤ → Submodule ℂ K0} (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
    (hsep : ∀ x y : K0, (∀ z k, p.coefficient z k x = p.coefficient z k y) → x = y)
    (Rplus : Subring K0) (hR : ∀ x, x ∈ Rplus ↔ ∀ z k, k < 0 → p.coefficient z k x = 0) :
    ∃ (gA : ℤ × ZMod 2 → Submodule ℤ Rplus) (_ : GradedRing gA), ∀ w x,
      x ∈ gA w ↔ (if w.2 = 0 then x.val ∈ G w.1 else x = 0) := by
  classical
  let gA : ℤ × ZMod 2 → Submodule ℤ Rplus := fun w =>
    if w.2 = 0 then
      ((G w.1).restrictScalars ℤ).comap (Rplus.subtype.toAddMonoidHom.toIntLinearMap)
    else ⊥
  have hgA : ∀ w x, x ∈ gA w ↔ (if w.2 = 0 then x.val ∈ G w.1 else x = 0) := by
    intro w x
    change x ∈ (if w.2 = 0 then _ else _) ↔ _
    split_ifs
    · exact Iff.rfl
    · exact Submodule.mem_bot ℤ
  have hdeg : ∀ (w : ℤ × ZMod 2) (x : gA w) z k, p.coefficient z k x.val.val ≠ 0 →
      ((2 * (z : ℤ) + k * degA, 0) : ℤ × ZMod 2) = w := by
    intro w x z k hne
    have h := (hgA w x.val).1 x.2
    split_ifs at h with h0
    · exact Prod.ext (coeff_degree_gen p p.coefficient rfl h hne) h0.symm
    · rw [h] at hne
      exact absurd (map_zero _) hne
  have hmon : SetLike.GradedMonoid gA := by
    refine { one_mem := ?_, mul_mem := ?_ }
    · rw [hgA]
      simp only [Prod.snd_zero, Prod.fst_zero, ite_true]
      exact p.one_mem
    · intro v w x y hx hy
      rw [hgA] at hx hy ⊢
      by_cases hv : v.2 = 0
      · by_cases hw : w.2 = 0
        · rw [ite_eq_left hv] at hx
          rw [ite_eq_left hw] at hy
          rw [ite_eq_left (by rw [Prod.snd_add, hv, hw, add_zero])]
          exact p.mul_mem v.1 w.1 ⟨_, hx⟩ ⟨_, hy⟩
        · rw [ite_eq_right hw] at hy
          rw [hy, mul_zero]
          split_ifs
          · exact zero_mem _
          · rfl
      · rw [ite_eq_right hv] at hx
        rw [hx, zero_mul]
        split_ifs
        · exact zero_mem _
        · rfl
  have hint : DirectSum.IsInternal gA := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      refine DFinsupp.ext fun w => Subtype.ext (Subtype.ext (hsep _ _ fun z k => ?_))
      by_contra hne
      have hw := hdeg w (a w) z k fun h => hne (h.trans (map_zero _).symm)
      have h1 := congrArg (fun x : Rplus => p.coefficient z k x.val) ha
      beta_reduce at h1
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, AddSubmonoidClass.coe_finsetSum,
        map_sum, Finset.sum_eq_single w (fun v _ hv => by
          by_contra hne'
          exact hv ((hdeg v (a v) z k hne').symm.trans hw)) (fun hn => by
          rw [DFinsupp.notMem_support_iff.1 hn]
          exact map_zero _)] at h1
      exact hne h1
    · intro x
      obtain ⟨s, c, hc, hsum, hcoef⟩ := laurent_exists_components p x.val
      have hcR : ∀ n, c n ∈ Rplus := fun n => (hR _).2 fun z k hk => by
        rw [hcoef, (hR _).1 x.2 z k hk, ite_self]
      refine ⟨∑ n ∈ s, DirectSum.of (fun w => gA w) (n, 0) ⟨⟨c n, hcR n⟩, (hgA _ _).2 (by
        simp only [ite_true]
        exact hc n)⟩, ?_⟩
      rw [map_sum]
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine (Finset.sum_congr rfl fun n _ => ?_).trans hsum
      rw [DirectSum.coeAddMonoidHom_of]
  letI := hmon
  letI := hint.chooseDecomposition
  exact ⟨gA, {}, hgA⟩

end HodgeAtoms

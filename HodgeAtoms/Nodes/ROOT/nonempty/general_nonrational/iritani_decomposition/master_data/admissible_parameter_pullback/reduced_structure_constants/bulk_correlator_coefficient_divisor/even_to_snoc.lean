module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.perm_homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.SuccPred
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped Classical DirectSum Simplicial

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Moving one even-degree insertion to the last slot does not change the numerical
primary correlator. -/
theorem numericalPrimaryCorrelator_even_to_snoc
    (Y : SmoothProjectiveComplexVariety)
    (d : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.over.hom)
    {n : ℕ} (degT : Fin (n + 1) → ℕ)
    (c : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degT i)))
    (p : Fin (n + 1)) (hEven : Even (degT p)) :
    let H : ℕ → Type := fun r =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    numericalPrimaryCorrelator Y (n + 1) d
        (fun i => DirectSum.of H (degT i) (c i)) =
      numericalPrimaryCorrelator Y (n + 1) d
        (Fin.snoc
          (fun j : Fin n => DirectSum.of H (degT (p.succAbove j)) (c (p.succAbove j)))
          (DirectSum.of H (degT p) (c p))) := by
  intro H
  classical
  let F : Fin (n + 1) → ⨁ r : ℕ, H r := fun i => DirectSum.of H (degT i) (c i)
  let base : Fin n → ⨁ r : ℕ, H r := fun j => F (p.succAbove j)
  let D : Fin (n + 1) → ⨁ r : ℕ, H r := Fin.snoc base (F p)
  change numericalPrimaryCorrelator Y (n + 1) d F =
    numericalPrimaryCorrelator Y (n + 1) d D
  -- The permutation of the new slots that recovers the original order.
  let g : Fin (n + 1) → Fin (n + 1) := fun j =>
    if hlast : j = Fin.last n then p
    else if hlt : j < p then j
    else ⟨j.val + 1, by
      have hjlt : j.val < n := by
        have hne : j.val ≠ n := by
          intro hval
          apply hlast
          exact Fin.ext (by simpa using hval)
        have := j.isLt
        omega
      omega⟩
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if hi : i = p then Fin.last n
    else if hlt : i < p then i
    else ⟨i.val - 1, by
      have hgt : p < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
      have h1 : p.val < i.val := hgt
      have := i.isLt
      omega⟩
  have hfg : ∀ j, f (g j) = j := by
    intro j
    by_cases hlast : j = Fin.last n
    · have hg : g j = p := by simp [g, hlast]
      rw [hg]
      have hfp : f p = Fin.last n := by simp [f]
      rw [hfp, hlast]
    · have hjlt : j.val < n := by
        have hne : j.val ≠ n := by
          intro hval
          apply hlast
          exact Fin.ext (by simpa using hval)
        have := j.isLt
        omega
      by_cases hlt : j < p
      · have hg : g j = j := by simp [g, hlast, hlt]
        rw [hg]
        have hjne : j ≠ p := ne_of_lt hlt
        simp [f, hjne, hlt]
      · have hpj : p.val ≤ j.val := not_lt.mp hlt
        let jp : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        have hg : g j = jp := by
          dsimp only [g]
          rw [dif_neg hlast, dif_neg hlt]
        rw [hg]
        have hpjp : p < jp := by
          rw [Fin.lt_def]
          dsimp only [jp]
          omega
        have hne : jp ≠ p := ne_of_gt hpjp
        have hnlt : ¬ jp < p := not_lt.mpr (le_of_lt hpjp)
        have hf : f jp = j := by
          dsimp only [f]
          rw [dif_neg hne, dif_neg hnlt]
          apply Fin.ext
          dsimp only [jp]
          have := j.isLt
          omega
        exact hf
  have hgf : ∀ i, g (f i) = i := by
    intro i
    by_cases hip : i = p
    · have hf : f i = Fin.last n := by simp [f, hip]
      rw [hf]
      have hglast : g (Fin.last n) = p := by simp [g]
      rw [hglast, hip]
    · by_cases hlt : i < p
      · have hf : f i = i := by simp [f, hip, hlt]
        rw [hf]
        have hlast_i : i ≠ Fin.last n := by
          intro h
          rw [h] at hlt
          exact not_lt_of_ge (Fin.le_last p) hlt
        simp [g, hlast_i, hlt]
      · have hgt : p < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hip)
        let im : Fin (n + 1) := ⟨i.val - 1, by
          have hpv : p.val < i.val := hgt
          have := i.isLt
          omega⟩
        have hf : f i = im := by
          dsimp only [f]
          rw [dif_neg hip, dif_neg hlt]
        rw [hf]
        have him_last : im ≠ Fin.last n := by
          intro h
          have hv : im.val = n := by simpa [Fin.last] using congrArg Fin.val h
          dsimp only [im] at hv
          have := i.isLt
          omega
        have him_not_lt : ¬ im < p := by
          rw [Fin.lt_def]
          have hpv : p.val < i.val := hgt
          dsimp only [im]
          omega
        have hg : g im = i := by
          dsimp only [g]
          rw [dif_neg him_last, dif_neg him_not_lt]
          apply Fin.ext
          dsimp only [im]
          have hpv : p.val < i.val := hgt
          omega
        exact hg
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := g, invFun := f, left_inv := hfg, right_inv := hgf }
  -- The deleted tuple is the original tuple composed with `g`.
  have hD : ∀ j : Fin (n + 1), D j = F (g j) := by
    intro j
    by_cases hlast : j = Fin.last n
    · rw [hlast]
      simp [D, g]
    · have hjlt : j.val < n := by
        have hne : j.val ≠ n := by
          intro hval
          apply hlast
          exact Fin.ext (by simpa using hval)
        have := j.isLt
        omega
      let q : Fin n := ⟨j.val, hjlt⟩
      have hjq : j = q.castSucc := Fin.ext rfl
      have hDq : D j = base q := by
        rw [hjq]
        dsimp only [D]
        simp only [Fin.snoc_castSucc]
      rw [hDq]
      dsimp only [base]
      congr 1
      -- Show `p.succAbove q = g j`.
      by_cases hle : q.succ ≤ p
      · have hsucc := Fin.succAbove_of_succ_le p q hle
        have hjltp : j < p := by
          rw [Fin.lt_def]
          have hq : q.val + 1 ≤ p.val := by
            rw [Fin.le_def] at hle
            simpa using hle
          dsimp only [q] at hq
          omega
        rw [hsucc]
        have hgj : g j = j := by
          dsimp only [g]
          rw [dif_neg hlast, dif_pos hjltp]
        rw [hgj]
        exact Fin.ext rfl
      · have hq : ¬ q.val + 1 ≤ p.val := by
          intro h
          exact hle (by rw [Fin.le_def]; simpa using h)
        have hlt : p < q.succ := by
          rw [Fin.lt_def]
          simp only [Fin.val_succ]
          omega
        have hsucc := Fin.succAbove_of_lt_succ p q hlt
        have hnotp : ¬ j < p := by
          rw [Fin.lt_def]
          intro hjp
          have hq' : ¬ q.val + 1 ≤ p.val := hq
          dsimp only [q] at hq'
          omega
        rw [hsucc]
        have hgj : g j = ⟨j.val + 1, by omega⟩ := by
          dsimp only [g]
          rw [dif_neg hlast, dif_neg hnotp]
        rw [hgj]
        exact Fin.ext rfl
  have hD_eq : D = fun i => DirectSum.of H (degT (g i)) (c (g i)) := by
    funext i
    rw [hD i]
  -- Koszul sign of this permutation is one.
  have hperm_even : ∀ {m : ℕ} (w : Fin m → ℤ) (τ : Equiv.Perm (Fin m)),
      (∀ a b, a < b → τ b < τ a → Even (w (τ a)) ∨ Even (w (τ b))) →
        bulkKoszulSign w τ = 1 := by
    intro m w τ h
    rw [bulkKoszulSign_pow_eq]
    have hzero : (∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ Odd (w (τ a)) ∧ Odd (w (τ b)) ∧ τ b < τ a then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a < b ∧ τ b < τ a
      · rcases hab with ⟨hab1, hab2⟩
        rcases h a b hab1 hab2 with hq | hq
        · rw [ite_eq_right (fun hc => Int.not_odd_iff_even.mpr hq hc.2.1)]
        · rw [ite_eq_right (fun hc => Int.not_odd_iff_even.mpr hq hc.2.2.1)]
      · rw [ite_eq_right (fun hc => hab ⟨hc.1, hc.2.2.2⟩)]
    rw [hzero, pow_zero]
  have hsign : bulkKoszulSign (fun i => (degT i : ℤ)) σ = 1 := by
    apply hperm_even
    intro a b hab hba
    by_cases hb : b = Fin.last n
    · right
      have hgb : σ b = p := by simp [σ, g, hb]
      rw [hgb]
      rcases hEven with ⟨r, hr⟩
      exact ⟨(r : ℤ), by omega⟩
    · exfalso
      have hbval : b.val < n := by
        have hne : b.val ≠ n := by
          intro hval
          apply hb
          exact Fin.ext (by simpa using hval)
        have := b.isLt
        omega
      have haval : a.val < n := by
        have habv : a.val < b.val := hab
        omega
      have han : a ≠ Fin.last n := by
        intro h
        rw [h] at haval
        simp at haval
      have hga : (σ a).val = if a < p then a.val else a.val + 1 := by
        change (g a).val = _
        dsimp only [g]
        by_cases hap : a < p
        · rw [dif_neg han, dif_pos hap]
          simp [hap]
        · rw [dif_neg han, dif_neg hap]
          simp [hap]
      have hgbv : (σ b).val = if b < p then b.val else b.val + 1 := by
        change (g b).val = _
        dsimp only [g]
        by_cases hbp : b < p
        · rw [dif_neg hb, dif_pos hbp]
          simp [hbp]
        · rw [dif_neg hb, dif_neg hbp]
          simp [hbp]
      rw [Fin.lt_def] at hba
      by_cases hbp : b < p
      · have hap : a < p := lt_trans hab hbp
        rw [hga, hgbv, if_pos hap, if_pos hbp] at hba
        have habv : a.val < b.val := hab
        omega
      · by_cases hap : a < p
        · rw [hga, hgbv, if_pos hap, if_neg hbp] at hba
          have habv : a.val < b.val := hab
          omega
        · rw [hga, hgbv, if_neg hap, if_neg hbp] at hba
          have habv : a.val < b.val := hab
          omega
  have hnum := numericalPrimaryCorrelator_perm_homogeneous Y (n + 1) d σ degT c
  rw [hsign] at hnum
  simp only [Int.cast_one, one_mul] at hnum
  simp only [σ, Equiv.coe_fn_mk] at hnum
  have hnumH : numericalPrimaryCorrelator Y (n + 1) d
      (fun i => DirectSum.of H (degT (g i)) (c (g i))) =
      numericalPrimaryCorrelator Y (n + 1) d F := by
    simpa only [H, F] using hnum
  rw [← hD_eq] at hnumH
  exact hnumH.symm

end HodgeAtoms

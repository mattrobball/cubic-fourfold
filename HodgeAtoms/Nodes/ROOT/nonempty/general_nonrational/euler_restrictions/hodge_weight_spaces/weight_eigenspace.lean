module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Pi.Irrational
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

open TauCeti TauCeti.Hodge
open scoped DirectSum

namespace HodgeAtoms

/-- Integer powers of the point `exp(i)` of the circle are distinct. -/
theorem circleExpOne_zpow_injective {m n : ℤ}
    (h : ((Circle.exp 1 : Circle) : ℂ) ^ m = ((Circle.exp 1 : Circle) : ℂ) ^ n) : m = n := by
  have hne : ((Circle.exp 1 : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h1 : ((Circle.exp 1 : Circle) : ℂ) ^ (m - n) = 1 := by
    rw [zpow_sub₀ hne, h, div_self (zpow_ne_zero _ hne)]
  have h2 : Complex.exp (((m - n : ℤ) : ℂ) * Complex.I) = 1 := by
    rw [← h1, Circle.coe_exp, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
  have hk' : ((m - n : ℤ) : ℂ) = k * (2 * Real.pi) := by
    have hI := Complex.I_ne_zero
    apply mul_right_cancel₀ hI
    rw [hk]
    ring
  have hreal : ((m - n : ℤ) : ℝ) = k * (2 * Real.pi) := by exact_mod_cast hk'
  by_cases hk0 : k = 0
  · subst hk0
    have : ((m - n : ℤ) : ℝ) = 0 := by simpa using hreal
    have : m - n = 0 := by exact_mod_cast this
    omega
  · exfalso
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    apply irrational_pi
    refine ⟨((m - n : ℤ) : ℚ) / (2 * k), ?_⟩
    push_cast at hreal ⊢
    field_simp
    linarith

/-- Let `D` be a finite Hodge bigrading of `W` and `e : W ≃ Y'` a complex-linear equivalence
carrying each piece `(p, q)` with `p, q ≥ 0` onto `P p q` and every other piece to zero. Then the
vectors of `Y'` on which the transported circle action is the character `z ↦ z ^ w` are exactly
the sum of the `P p q` with `p - q = w`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.weight_eigenspace"]
theorem weightEigenspace_eq_iSup
    {W Y' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y'] [Module ℂ Y']
    {ω : Conjugation W} (D : CircleAction.Bigrading W ω) (e : W ≃ₗ[ℂ] Y')
    (P : ℕ → ℕ → Submodule ℂ Y')
    (hpieces : ∀ p q : ℤ, (D.piece (p, q)).map e.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then P p.toNat q.toNat else ⊥)
    (w : ℤ) :
    {x : Y' | ∀ z : Circle, e (D.complexWeightAction z (e.symm x)) = (z : ℂ) ^ w • x} =
      ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then P p q else ⊥) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    let z₀ : Circle := Circle.exp 1
    let v : W := e.symm x
    let f : ⨁ pq, D.piece pq :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).symm v
    have hfv : DirectSum.coeLinearMap D.piece f = v :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).apply_symm_apply v
    let c : ℤ × ℤ → ℂ := fun pq => (z₀ : ℂ) ^ (pq.1 - pq.2) - (z₀ : ℂ) ^ w
    let m : ∀ pq, D.piece pq →ₗ[ℂ] D.piece pq := fun pq => c pq • LinearMap.id
    let g : ⨁ pq, D.piece pq := DFinsupp.mapRange.linearMap m f
    have hL : ∀ u : ⨁ pq, D.piece pq,
        DirectSum.coeLinearMap D.piece
            (DFinsupp.mapRange.linearMap m u) =
          D.complexWeightAction z₀ (DirectSum.coeLinearMap D.piece u) -
            (z₀ : ℂ) ^ w • DirectSum.coeLinearMap D.piece u := by
      intro u
      induction u using DirectSum.induction_on with
      | zero => simp
      | of pq y =>
          have hmr : DFinsupp.mapRange.linearMap m
              (DirectSum.of (fun pq => D.piece pq) pq y) =
              DirectSum.of (fun pq => D.piece pq) pq (c pq • y) := by
            change DFinsupp.mapRange (fun pq => m pq) (fun pq => map_zero (m pq))
              (DFinsupp.single pq y) = DFinsupp.single pq (c pq • y)
            rw [DFinsupp.mapRange_single]
            rfl
          rw [hmr, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of,
            D.complexWeightAction_apply_of_mem z₀ y.2]
          simp only [c, sub_smul, Submodule.coe_sub, Submodule.coe_smul]
      | add a b ha hb =>
          simp only [map_add, ha, hb, smul_add]
          abel
    have hg0 : g = 0 := by
      apply D.isInternal.injective
      change DirectSum.coeLinearMap D.piece (DFinsupp.mapRange.linearMap m f) =
        DirectSum.coeLinearMap D.piece 0
      rw [map_zero, hL f, hfv]
      have := hx z₀
      apply e.injective
      rw [map_sub, map_zero, map_smul, this]
      simp [v]
    have hfzero : ∀ pq : ℤ × ℤ, pq.1 - pq.2 ≠ w → f pq = 0 := by
      intro pq hpq
      have hcomp : c pq • (f pq) = 0 := by
        have := congrArg (fun u : ⨁ pq, D.piece pq => u pq) hg0
        simpa [g, m, DFinsupp.mapRange_apply] using this
      have hc : c pq ≠ 0 := fun h0 => hpq (circleExpOne_zpow_injective (sub_eq_zero.1 h0))
      exact (smul_eq_zero.1 hcomp).resolve_left hc
    have hxsum : x = ∑ pq ∈ DFinsupp.support f, e (f pq : W) := by
      have : v = ∑ pq ∈ DFinsupp.support f, (f pq : W) := by
        rw [← hfv]
        exact DirectSum.coeLinearMap_eq_dfinsuppSum _ _
      calc x = e v := by simp [v]
        _ = _ := by rw [this, map_sum]
    rw [hxsum]
    refine Submodule.sum_mem _ fun pq _ => ?_
    by_cases hw : pq.1 - pq.2 = w
    · obtain ⟨p, q⟩ := pq
      have hmem : e (f (p, q) : W) ∈ (D.piece (p, q)).map e.toLinearMap :=
        ⟨_, (f (p, q)).2, rfl⟩
      rw [hpieces p q] at hmem
      by_cases h : 0 ≤ p ∧ 0 ≤ q
      · rw [ite_eq_left h] at hmem
        have hcast : ((p.toNat : ℕ) : ℤ) - (q.toNat : ℕ) = w := by
          rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2]
          exact hw
        refine Submodule.mem_iSup_of_mem p.toNat (Submodule.mem_iSup_of_mem q.toNat ?_)
        rw [ite_eq_left hcast]
        exact hmem
      · rw [ite_eq_right h, Submodule.mem_bot] at hmem
        rw [hmem]
        exact Submodule.zero_mem _
    · rw [hfzero pq hw]
      simp
  · intro x hx z
    have hx' : x ∈ (⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then P p q else ⊥ : Submodule ℂ Y') := hx
    clear hx
    induction hx' using Submodule.iSup_induction' with
    | mem p y hy =>
        induction hy using Submodule.iSup_induction' with
        | mem q y hy =>
            by_cases hw : (p : ℤ) - q = w
            · rw [ite_eq_left hw] at hy
              have hmap := hpieces p q
              simp only [Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast] at hmap
              rw [← hmap] at hy
              obtain ⟨u, hu, rfl⟩ := hy
              have hact := D.complexWeightAction_apply_of_mem z (pq := (p, q)) hu
              simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
              rw [hact, map_smul]
              simp only [hw]
            · rw [ite_eq_right hw, Submodule.mem_bot] at hy
              simp [hy]
        | zero => simp
        | add a b _ _ ha hb =>
            simp only [map_add, smul_add, ha, hb]
    | zero => simp
    | add a b _ _ ha hb =>
        simp only [map_add, smul_add, ha, hb]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_insertion_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The induction step G5 of route #103215: assuming the three-point degree-zero vanishing
for a positive power at the last marking, the fixed-class degree-zero descendant correlator
with a single power `b` at the last marking is `(n - 3)!`-multinomial normalized, namely the
rational cup pairing when `b = n - 1` and zero otherwise. -/
theorem degreeZero_descendantCorrelators_single_power
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let TY := TopCat.of (ComplexPoint Y.over)
    let piece : ℕ → Type := fun r => ↥(TY.singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let H := ⨁ r : ℕ, piece r
    let comp :
        (DirectSum ℕ fun d => (AlgebraicTopology.Singular.Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let rationalIntegrationH : H →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp comp.symm.toLinearMap
    let BQ : LinearMap.BilinForm ℚ H :=
      (LinearMap.mul ℚ H).compr₂ rationalIntegrationH
    let powers : ℕ → Fin (n + 2) → ℕ := fun b i =>
      if i = Fin.last (n + 1) then b else 0
    (∀ (b : ℕ), 1 ≤ b → ∀ γ : Fin 3 → H,
      (descendantCorrelators Y 3 (fun i => if i = Fin.last 2 then b else 0)).1 0 γ = 0) →
    (1 ≤ n → ∀ (b : ℕ) (w : Fin n → H) (α β : H),
      (descendantCorrelators Y (n + 2) (powers b)).1 0 (Fin.cons α (Fin.snoc w β)) =
        if b = n - 1 then BQ (α * (List.ofFn w).prod) β else 0) := by
  intro TY piece H comp N rationalIntegrationH BQ powers hG4
  classical
  have hBQ_apply : ∀ x y : H, BQ x y = rationalIntegrationH (x * y) := by
    intro x y
    show (LinearMap.mul ℚ H).compr₂ rationalIntegrationH x y = rationalIntegrationH (x * y)
    simp [LinearMap.mul_apply_apply]
  have hprod_cons_snoc : ∀ (q : ℕ) (a : H) (f : Fin q → H) (c : H),
      (List.ofFn (Fin.cons a (Fin.snoc f c))).prod = (a * (List.ofFn f).prod) * c := by
    intro q a f c
    have hw : List.ofFn (Fin.snoc f c) = (List.ofFn f).concat c := by
      rw [List.ofFn_succ']
      simp
    rw [List.ofFn_cons, hw, List.concat_eq_append, List.prod_cons, List.prod_append]
    simp [mul_assoc]
  have hprod_ones : ∀ q : ℕ, (List.ofFn (fun _ : Fin q => (1 : H))).prod = 1 := by
    intro q
    rw [List.ofFn_const, List.prod_replicate]
    simp
  have hpow_cons : ∀ (q : ℕ) (b : ℕ),
      (fun i : Fin (q + 2) => if i = Fin.last (q + 1) then b else 0) =
        Fin.cons 0 (fun i : Fin (q + 1) => if i = Fin.last q then b else 0) := by
    intro q b
    funext i
    refine Fin.cases ?_ (fun t => ?_) i
    · rw [Fin.cons_zero]
      have h0 : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_last] at hv
        omega
      simp [h0]
    · rw [Fin.cons_succ]
      have hiff : Fin.succ t = Fin.last (q + 1) ↔ t = Fin.last q := by
        constructor
        · intro h
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv ⊢
          omega
        · intro h
          rw [h, Fin.succ_last]
      by_cases ht : t = Fin.last q
      · have h1 : Fin.succ t = Fin.last (q + 1) := hiff.mpr ht
        simp [ht]
      · have h1 : Fin.succ t ≠ Fin.last (q + 1) := fun h => ht (hiff.mp h)
        simp [ht, h1]
  have key : ∀ m : ℕ, 1 ≤ m →
      ∀ (b : ℕ) (w : Fin m → H) (α β : H),
        (descendantCorrelators Y (m + 2)
            (fun i => if i = Fin.last (m + 1) then b else 0)).1 0
          (Fin.cons α (Fin.snoc w β)) =
          if b = m - 1 then BQ (α * (List.ofFn w).prod) β else 0 := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ k ih =>
      rcases k with _ | j
      · intro hm b w α β
        change (descendantCorrelators Y 3
            (fun i : Fin 3 => if i = Fin.last 2 then b else 0)).1 0
            (Fin.cons α (Fin.snoc w β)) =
          if b = 0 then BQ (α * (List.ofFn w).prod) β else 0
        by_cases hb : b = 0
        · subst hb
          rw [ite_eq_left rfl]
          have hpow0 : (fun i : Fin 3 => if i = Fin.last 2 then (0 : ℕ) else 0) =
              fun _ : Fin 3 => 0 := by
            funext i
            simp
          rw [hpow0]
          have hprod : (List.ofFn (Fin.cons α (Fin.snoc w β))).prod = (α * w 0) * β := by
            have hw : List.ofFn w = [w 0] := rfl
            rw [hprod_cons_snoc 1 α w β, hw]
            simp
          have hprodw : (List.ofFn w).prod = w 0 := by
            have hw : List.ofFn w = [w 0] := rfl
            rw [hw]
            simp
          have h3 : (descendantCorrelators Y 3 (fun _ => 0)).1 0
                (Fin.cons α (Fin.snoc w β)) =
              rationalIntegrationH (List.ofFn (Fin.cons α (Fin.snoc w β))).prod := by
            exact degreeZero_descendantCorrelators_three_zero Y (Fin.cons α (Fin.snoc w β))
          rw [h3, hprod, hBQ_apply, hprodw]
        · have hb1 : 1 ≤ b := by omega
          rw [ite_eq_right hb]
          exact hG4 b hb1 (Fin.cons α (Fin.snoc w β))
      · intro hm b w α β
        let k : ℕ := Nat.succ j
        have hk1 : 1 ≤ k := by simp [k]
        let w' : Fin k → H := fun _ => (1 : H)
        let P : H := (α * (List.ofFn w).prod) * β
        let bString : Fin (k + 2) → ℕ := fun i =>
          if i = Fin.last (k + 1) then b else 0
        let αString : Fin (k + 2) → H := Fin.cons (1 : H) (Fin.snoc w' P)
        let al : Fin (k + 3) → H := Fin.cons α (Fin.snoc w β)
        let al' : Fin (k + 3) → H := Fin.cons (1 : H) αString
        have hprod_al : (List.ofFn al).prod = P := by
          have h := hprod_cons_snoc (k + 1) α w β
          simpa [al, P] using h
        have hprod_αString : (List.ofFn αString).prod = P := by
          have hw : List.ofFn (Fin.snoc w' P) = (List.ofFn w').concat P := by
            rw [List.ofFn_succ']
            simp
          have hsnocProd : (List.ofFn (Fin.snoc w' P)).prod = (List.ofFn w').prod * P := by
            rw [hw, List.concat_eq_append, List.prod_append]
            simp
          rw [show αString = Fin.cons (1 : H) (Fin.snoc w' P) from rfl,
            List.ofFn_cons, List.prod_cons, hsnocProd, hprod_ones k]
          simp
        have hprod_al' : (List.ofFn al').prod = P := by
          rw [show al' = Fin.cons (1 : H) αString from rfl,
            List.ofFn_cons, List.prod_cons, hprod_αString]
          simp
        have hG3 := degreeZero_descendantCorrelators_insertion_product Y (n := k + 3)
          (by omega : 1 ≤ k + 3)
          (fun i : Fin (k + 3) => if i = Fin.last (k + 2) then b else 0)
          al al' (by rw [hprod_al, hprod_al'])
        have hLHS' : (descendantCorrelators Y (k + 3)
              (fun i : Fin (k + 3) => if i = Fin.last (k + 2) then b else 0)).1 0
              (Fin.cons α (Fin.snoc w β)) =
            (descendantCorrelators Y (k + 3)
              (fun i : Fin (k + 3) => if i = Fin.last (k + 2) then b else 0)).1 0 al' := by
          simpa [al] using hG3
        have hpow : (fun i : Fin (k + 3) =>
              if i = Fin.last (k + 2) then b else 0) = Fin.cons 0 bString := by
          simpa [bString] using hpow_cons (k + 1) b
        have hString := (descendantString Y (k + 2) 0
          (Or.inr (by omega : 3 ≤ k + 2)) bString αString).1
        have hstep : (descendantCorrelators Y (k + 3)
              (fun i : Fin (k + 3) => if i = Fin.last (k + 2) then b else 0)).1 0 al' =
            ∑ i : Fin (k + 2), if bString i = 0 then 0 else
              (descendantCorrelators Y (k + 2)
                (Function.update bString i (bString i - 1))).1 0 αString := by
          rw [hpow]
          simpa [al'] using hString
        have hsum_zero (hb0 : b = 0) :
            (∑ i : Fin (k + 2), if bString i = 0 then 0 else
              (descendantCorrelators Y (k + 2)
                (Function.update bString i (bString i - 1))).1 0 αString) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hbi : bString i = 0 := by simp [bString, hb0]
          rw [hbi]
          simp
        have hsum_ne (hb0 : b ≠ 0) :
            (∑ i : Fin (k + 2), if bString i = 0 then 0 else
              (descendantCorrelators Y (k + 2)
                (Function.update bString i (bString i - 1))).1 0 αString) =
            (descendantCorrelators Y (k + 2)
              (Function.update bString (Fin.last (k + 1)) (b - 1))).1 0 αString := by
          rw [Fin.sum_univ_castSucc]
          have hsum_cast : (∑ i : Fin (k + 1),
              if bString i.castSucc = 0 then 0 else
                (descendantCorrelators Y (k + 2)
                  (Function.update bString i.castSucc (bString i.castSucc - 1))).1 0
                  αString) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hbi : bString i.castSucc = 0 := by
              simp [bString, Fin.castSucc_ne_last]
            rw [hbi]
            simp
          rw [hsum_cast, zero_add]
          have hlast : bString (Fin.last (k + 1)) = b := by simp [bString]
          rw [hlast]
          simp [hb0]
        have hupdate : Function.update bString (Fin.last (k + 1)) (b - 1) =
            fun i : Fin (k + 2) => if i = Fin.last (k + 1) then b - 1 else 0 := by
          funext i
          by_cases hi : i = Fin.last (k + 1)
          · subst hi
            rw [Function.update_self]
            simp
          · rw [Function.update_apply, ite_eq_right hi]
            simp [bString, hi]
        have hBQ_eq : BQ (1 * (List.ofFn w').prod) P =
            BQ (α * (List.ofFn w).prod) β := by
          rw [hBQ_apply, hBQ_apply, hprod_ones k, mul_one]
          show rationalIntegrationH ((1 : H) * P) =
            rationalIntegrationH ((α * (List.ofFn w).prod) * β)
          rw [one_mul]
        have hk_sub : j + 1 + 1 - 1 = k := by simp [k]
        rw [hLHS', hstep, hk_sub]
        by_cases hb0 : b = 0
        · rw [hsum_zero hb0]
          have hbk : ¬ b = k := by subst hb0; omega
          rw [ite_eq_right hbk]
        · rw [hsum_ne hb0, hupdate]
          have hIH := ih (by omega : 1 ≤ k) (b - 1) w' (1 : H) P
          have hIH' : (descendantCorrelators Y (k + 2)
                (fun i : Fin (k + 2) =>
                  if i = Fin.last (k + 1) then b - 1 else 0)).1 0
                αString =
              if b - 1 = k - 1 then BQ (1 * (List.ofFn w').prod) P else 0 := by
            simpa [αString, k] using hIH
          rw [hIH']
          by_cases hbk : b = k
          · have hb1 : b - 1 = k - 1 := by omega
            rw [ite_eq_left hb1, ite_eq_left hbk, hBQ_eq]
          · have hb1 : ¬ b - 1 = k - 1 := by omega
            rw [ite_eq_right hb1, ite_eq_right hbk]
  intro hn b w α β
  dsimp only [powers]
  exact key n hn b w α β

end HodgeAtoms

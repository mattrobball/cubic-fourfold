module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The psi-capped virtual class decomposes into a pullback and section classes. -/
theorem descendantPsiCapClass_divisor_chow
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (b : Fin n → ℕ)
    (s : ∀ i, Stack.ForgettingMarkedSection Y n β hStable i) :
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    let q := (Stack.actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : Stack.IsSeparatedDMFiniteType M) (hM' : Stack.IsSeparatedDMFiniteType M')
      (flat : Stack.IsFlatMorphismDMStacks q.left)
      (pure : Stack.IsPureRelativeDimensionDMStacks q.left 1)
      (hσ : ∀ i, Stack.IsProperMorphismDMStacks hM hM' (s i).hom) (d : ℕ),
      descendantPsiCapClass Y (n + 1) β (Fin.cons 0 b) ((d : ℤ) + ((1 : ℕ) : ℤ)) =
        Stack.rationalChowFlatPullback hM' hM q flat 1 pure (d : ℤ)
          (descendantPsiCapClass Y n β b (d : ℤ)) +
        ∑ i : Fin n, if b i = 0 then 0 else
          Stack.chowProperPushforward ℂ ((d : ℤ) + ((1 : ℕ) : ℤ)) hM hM' (s i).hom (hσ i)
            (descendantPsiCapClass Y n β (Function.update b i (b i - 1)) ((d : ℤ) + ((1 : ℕ) : ℤ))) := by
  intro M M' q hM hM' flat pure hσ d
  let k : ℤ := (d : ℤ) + 1
  classical
  let A : ℤ → Type 1 := fun j => Stack.rationalChowGroup M.X j
  let B : ℤ → Type 1 := fun j => Stack.rationalChowGroup M'.X j
  let Vn : ∀ j, A j := fun j => Stack.virtualFundamentalClass Y n β j
  let Vn1 : ∀ j, B j := fun j => Stack.virtualFundamentalClass Y (n + 1) β j
  have hpowers := Stack.forgettingSectionPowers Y n β hStable s hM hM' flat pure hσ
  obtain ⟨hM0, hM'0, flat0, pure0, proper0, hV, _, hfac⟩ :=
    Stack.unitForgetting Y n β hStable
  have cast_proof : ∀ {C : ℤ → Type 1} {a b : ℤ} (h1 h2 : a = b) (x : C a),
      cast (congrArg C h1) x = cast (congrArg C h2) x := by
    intro C a b h1 h2 x
    exact congrArg (fun h => cast (congrArg C h) x) (Subsingleton.elim h1 h2)
  have cast_refl : ∀ {C : ℤ → Type 1} {a : ℤ} (h : a = a) (x : C a),
      cast (congrArg C h) x = x := by
    intro C a h x
    rw [show h = rfl from Subsingleton.elim h rfl]
    rfl
  have cast_trans : ∀ {C : ℤ → Type 1} {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : C a),
      cast (congrArg C h2) (cast (congrArg C h1) x) =
        cast (congrArg C (h1.trans h2)) x := by
    intro C a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have cast_add : ∀ {C : ℤ → Type 1} [∀ j, AddCommGroup (C j)] {a b : ℤ} (h : a = b)
      (x y : C a),
      cast (congrArg C h) (x + y) =
        cast (congrArg C h) x + cast (congrArg C h) y := by
    intro C _ a b h x y
    cases h
    rfl
  have cast_zero : ∀ {C : ℤ → Type 1} [∀ j, AddCommGroup (C j)] {a b : ℤ} (h : a = b),
      cast (congrArg C h) (0 : C a) = 0 := by
    intro C _ a b h
    cases h
    rfl
  have cast_fun : ∀ {C : ℤ → Type 1} {a b : ℤ} (h : a = b) (x : ∀ j, C j),
      cast (congrArg C h) (x a) = x b := by
    intro C a b h x
    cases h
    rfl
  let P : ∀ j : ℤ, A j →ₗ[ℚ] B (j + ((1 : ℕ) : ℤ)) :=
    fun j => Stack.rationalChowFlatPullback hM' hM q flat 1 pure j
  have P_nat : ∀ {a b : ℤ} (h : a = b) (x : A a),
      cast (congrArg B (congrArg (fun l : ℤ => l + ((1 : ℕ) : ℤ)) h)) (P a x) =
        P b (cast (congrArg A h) x) := by
    intro a b h x
    cases h
    rfl
  have psi_nat_A : ∀ (i : Fin n) (e : ℕ) {a b : ℤ} (h : a = b) (x : A a),
      cast (congrArg A (congrArg (fun l : ℤ => l - (e : ℤ)) h))
        (Stack.stableMapPsiPower Y n β i e a x) =
      Stack.stableMapPsiPower Y n β i e b (cast (congrArg A h) x) := by
    intro i e a b h x
    cases h
    rfl
  let Sk : Fin n → ∀ j : ℤ, A j →ₗ[ℚ] B j :=
    fun i j => Stack.chowProperPushforward ℂ j hM hM' (s i).hom (hσ i)
  have Sk_nat : ∀ (i : Fin n) {a b : ℤ} (h : a = b) (x : A a),
      cast (congrArg B h) (Sk i a x) = Sk i b (cast (congrArg A h) x) := by
    intro i a b h x
    cases h
    rfl
  have psi_zero_A : ∀ (i : Fin n) (a : ℤ) (z : A a),
      Stack.stableMapPsiPower Y n β i 0 a z =
        cast (congrArg A (show a = a - ((0 : ℕ) : ℤ) by omega)) z := by
    intro i a z
    rw [Stack.stableMapPsiPower_eq.{0, 0} Y n β hM.1 i 0 a]
    change Stack.firstChernChowOperationIter M hM
      (Stack.stableMapPsiPowerCotangentModule Y n β hM.1
        (Stack.chosenStableMapMarkedCotangentPresentation Y n β hM.1) i) 0 a z = _
    exact Stack.firstChernChowOperationIter_zero M hM _ a
      (show a = a - ((0 : ℕ) : ℤ) by omega) z
  let Q : (∀ j, A j) →+ (∀ j, B j) :=
    { toFun := fun x j =>
        cast (congrArg B (show j - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = j by omega))
          (P (j - ((1 : ℕ) : ℤ)) (x (j - ((1 : ℕ) : ℤ))))
      map_zero' := by
        funext j
        have h : j - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = j := by omega
        change cast (congrArg B h)
            (P (j - ((1 : ℕ) : ℤ)) ((0 : ∀ k, A k) (j - ((1 : ℕ) : ℤ)))) = 0
        rw [show (0 : ∀ k, A k) (j - ((1 : ℕ) : ℤ)) = 0 from rfl, map_zero]
        exact cast_zero (C := B) h
      map_add' := by
        intro x y
        funext j
        have h : j - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = j := by omega
        change cast (congrArg B h)
            (P (j - ((1 : ℕ) : ℤ))
              (x (j - ((1 : ℕ) : ℤ)) + y (j - ((1 : ℕ) : ℤ)))) =
          cast (congrArg B h) (P (j - ((1 : ℕ) : ℤ)) (x (j - ((1 : ℕ) : ℤ)))) +
            cast (congrArg B h) (P (j - ((1 : ℕ) : ℤ)) (y (j - ((1 : ℕ) : ℤ))))
        rw [map_add]
        exact cast_add (C := B) h _ _ }
  let S : Fin n → (∀ j, A j) →+ (∀ j, B j) := fun i =>
    { toFun := fun x j => Sk i j (x j)
      map_zero' := by funext j; exact map_zero (Sk i j)
      map_add' := by intro x y; funext j; exact map_add (Sk i j) (x j) (y j) }
  let u : Fin n → (∀ j, A j) →+ (∀ j, A j) :=
    fun i => stableMapPsiPowerStep Y n β i
  let v : Fin n → (∀ j, B j) →+ (∀ j, B j) :=
    fun i => stableMapPsiPowerStep Y (n + 1) β i.succ
  have u_apply : ∀ (i : Fin n) (x : ∀ j, A j) (m : ℤ),
      u i x m =
        cast (congrArg A (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
          (Stack.stableMapPsiPower Y n β i 1 (m + 1) (x (m + 1))) := by
    intro i x m
    exact stableMapPsiPowerStep_apply Y n β i x m
  have v_apply : ∀ (i : Fin n) (x : ∀ j, B j) (m : ℤ),
      v i x m =
        cast (congrArg B (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
          (Stack.stableMapPsiPower Y (n + 1) β i.succ 1 (m + 1) (x (m + 1))) := by
    intro i x m
    exact stableMapPsiPowerStep_apply Y (n + 1) β i.succ x m
  have Q_succ : ∀ (x : ∀ j, A j) (m : ℤ), Q x (m + 1) = P m (x m) := by
    intro x m
    let h : m + 1 - ((1 : ℕ) : ℤ) = m := by omega
    have hx : cast (congrArg A h) (x (m + 1 - ((1 : ℕ) : ℤ))) = x m := cast_fun h x
    have hP := P_nat (a := m + 1 - ((1 : ℕ) : ℤ)) (b := m) h (x (m + 1 - ((1 : ℕ) : ℤ)))
    change cast (congrArg B
        (show m + 1 - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m + 1 by omega))
        (P (m + 1 - ((1 : ℕ) : ℤ)) (x (m + 1 - ((1 : ℕ) : ℤ)))) = P m (x m)
    have hproof : (show m + 1 - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m + 1 by omega) =
        congrArg (fun l : ℤ => l + ((1 : ℕ) : ℤ)) h := Subsingleton.elim _ _
    rw [hproof, hP, hx]
  have u_eq : ∀ (i : Fin n) (x : ∀ j, A j) (m : ℤ),
      u i x (m - ((1 : ℕ) : ℤ)) =
        Stack.stableMapPsiPower Y n β i 1 m (x m) := by
    intro i x m
    rw [u_apply]
    let h1 : m - ((1 : ℕ) : ℤ) + 1 = m := by omega
    have hproof : (show m - ((1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by omega) =
        congrArg (fun l : ℤ => l - ((1 : ℕ) : ℤ)) h1 := Subsingleton.elim _ _
    rw [hproof]
    rw [psi_nat_A i 1 h1 (x (m - ((1 : ℕ) : ℤ) + 1))]
    rw [cast_fun h1 x]
  have hs : ∀ (i : Fin n) (x : ∀ j, A j), v i (S i x) = 0 := by
    intro i x
    funext m
    change v i (S i x) m = 0
    rw [v_apply]
    have hzero := (hpowers i (m + 1) (x (m + 1))).1
    change cast (congrArg B (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
        (Stack.stableMapPsiPower Y (n + 1) β i.succ 1 (m + 1)
          (Sk i (m + 1) (x (m + 1)))) = 0
    rw [hzero]
    exact cast_zero (C := B) (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)
  have hd : ∀ (i j : Fin n), j ≠ i → ∀ (x : ∀ k, A k),
      v j (S i x) = S i (u j x) := by
    intro i j hji x
    funext m
    change v j (S i x) m = Sk i m (u j x m)
    rw [v_apply]
    let hV : m + 1 - ((1 : ℕ) : ℤ) = m := by omega
    let hU : m + 1 - ((1 : ℕ) : ℤ) = m := by omega
    change cast (congrArg B hV)
        (Stack.stableMapPsiPower Y (n + 1) β j.succ 1 (m + 1)
          (Sk i (m + 1) (x (m + 1)))) = Sk i m (u j x m)
    have hstep := (hpowers i (m + 1) (x (m + 1))).2.2.1 j hji
    change cast (congrArg B hV)
        (Stack.stableMapPsiPower Y (n + 1) β j.succ 1 (m + 1)
          (Sk i (m + 1) (x (m + 1)))) =
      Sk i m (u j x m) at *
    rw [hstep]
    change cast (congrArg B hV)
        (Sk i (m + 1 - ((1 : ℕ) : ℤ))
          (Stack.stableMapPsiPower Y n β j 1 (m + 1) (x (m + 1)))) =
      Sk i m (u j x m)
    rw [u_apply]
    have hSk := Sk_nat i hU
      (Stack.stableMapPsiPower Y n β j 1 (m + 1) (x (m + 1)))
    exact (cast_proof hV hU _).trans hSk
  have hv : ∀ (i : Fin n) (x : ∀ j, A j), v i (Q x) = Q (u i x) + S i x := by
    intro i x
    funext m
    change v i (Q x) m = Q (u i x) m + Sk i m (x m)
    rw [v_apply, Q_succ x m]
    let hV : m + 1 - ((1 : ℕ) : ℤ) = m := by omega
    let hPowIn : m + 1 - ((1 : ℕ) : ℤ) =
        m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) := by omega
    let hk : m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m := by omega
    let hSec : m - ((0 : ℕ) : ℤ) =
        m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) := by omega
    let psiPlus := Stack.stableMapPsiPower Y (n + 1) β i.succ 1 (m + 1) (P m (x m))
    change cast (congrArg B hV) psiPlus = Q (u i x) m + Sk i m (x m)
    have hp := hpowers i m (x m)
    dsimp only at hp
    have hpow := hp.2.2.2 1 le_rfl
    have hpow' : cast (congrArg B hPowIn) psiPlus =
        P (m - ((1 : ℕ) : ℤ))
            (Stack.stableMapPsiPower Y n β i 1 m (x m)) +
          cast (congrArg B hSec)
            (Sk i (m - ((0 : ℕ) : ℤ))
              (Stack.stableMapPsiPower Y n β i 0 m (x m))) := by
      dsimp only [psiPlus, P, Sk]
      exact hpow
    have hL_pow : cast (congrArg B hV) psiPlus =
        cast (congrArg B hk) (cast (congrArg B hPowIn) psiPlus) := by
      rw [cast_trans hPowIn hk psiPlus]
    have h_pure :
        cast (congrArg B hk)
          (P (m - ((1 : ℕ) : ℤ))
            (Stack.stableMapPsiPower Y n β i 1 m (x m))) =
          Q (u i x) m := by
      change cast (congrArg B hk)
          (P (m - ((1 : ℕ) : ℤ))
            (Stack.stableMapPsiPower Y n β i 1 m (x m))) =
        cast (congrArg B (show m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m by omega))
          (P (m - ((1 : ℕ) : ℤ)) ((u i x) (m - ((1 : ℕ) : ℤ))))
      rw [u_eq i x m]
    have h_sec :
        cast (congrArg B hk)
          (cast (congrArg B hSec)
            (Sk i (m - ((0 : ℕ) : ℤ))
              (Stack.stableMapPsiPower Y n β i 0 m (x m)))) =
          Sk i m (x m) := by
      let hzero : m = m - ((0 : ℕ) : ℤ) := by omega
      have hpsi0' : Stack.stableMapPsiPower Y n β i 0 m (x m) =
          cast (congrArg A hzero) (x m) := by
        rw [psi_zero_A i m (x m)]
      rw [hpsi0']
      have hSk := Sk_nat i hzero (x m)
      rw [← hSk]
      rw [cast_trans hzero hSec (Sk i m (x m))]
      rw [cast_trans (hzero.trans hSec) hk (Sk i m (x m))]
      exact cast_refl (C := B) ((hzero.trans hSec).trans hk) (Sk i m (x m))
    rw [hL_pow, hpow', cast_add (C := B) hk _ _, h_pure, h_sec]
  have hQ_V : Q Vn = Vn1 := by
    funext m
    let h : m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m := by omega
    change cast (congrArg B h)
        (P (m - ((1 : ℕ) : ℤ)) (Vn (m - ((1 : ℕ) : ℤ)))) = Vn1 m
    have hv := hV (m - ((1 : ℕ) : ℤ))
    change P (m - ((1 : ℕ) : ℤ)) (Vn (m - ((1 : ℕ) : ℤ))) =
        Vn1 (m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) at hv
    rw [hv]
    exact cast_fun h Vn1
  have hfold := descendantDivisorFold
    (fun i => stableMapPsiPowerStep Y n β i)
    (fun i => stableMapPsiPowerStep Y (n + 1) β i.succ)
    Q S hv hs hd
    (List.finRange n) (List.nodup_finRange n) b Vn
  have hfold_k := congrFun hfold k
  rw [hQ_V] at hfold_k
  let L : List (Fin n) :=
    (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  have hLHS_fold : List.foldl (fun a i => v i a) Vn1 L k =
      descendantPsiCapClass Y (n + 1) β (Fin.cons 0 b) k := by
    rw [descendantPsiCapClass_eq_fold Y (n + 1) β (Fin.cons 0 b) k]
    exact (descendantPsiCapClass_cons_zero Y n β b k).symm
  rw [Pi.add_apply, Finset.sum_apply, hLHS_fold] at hfold_k
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp [List.mem_finRange]
  rw [hto] at hfold_k
  refine hfold_k.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [Q_succ _ (d : ℤ), descendantPsiCapClass_eq_fold]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hbi : b i = 0
    · simp [hbi]
    · rw [if_neg hbi, if_neg hbi, descendantPsiCapClass_eq_fold]
      rfl

end HodgeAtoms

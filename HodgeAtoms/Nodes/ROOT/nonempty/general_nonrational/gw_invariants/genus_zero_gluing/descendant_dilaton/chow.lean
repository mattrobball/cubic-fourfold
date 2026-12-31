module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The Chow-level dilaton identity: pushing the psi-capped virtual class of
`M_{0,n+1}(Y, β)` with exponents `(1, b)` down along the first-marking forgetful morphism
gives `(n - 2)` times the psi-capped virtual class of `M_{0,n}(Y, β)` with exponents `b`. -/
theorem descendantPsiCapClass_dilaton_chow
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (b : Fin n → ℕ) :
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    let q := (Stack.actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : Stack.IsSeparatedDMFiniteType M) (hM' : Stack.IsSeparatedDMFiniteType M')
      (flat : Stack.IsFlatMorphismDMStacks q.left)
      (pure : Stack.IsPureRelativeDimensionDMStacks q.left 1)
      (proper : Stack.IsProperMorphismDMStacks hM' hM q) (k : ℤ),
      Stack.chowProperPushforward ℂ k hM' hM q proper
          (descendantPsiCapClass Y (n + 1) β (Fin.cons 1 b) k) =
        ((n : ℚ) - 2) • descendantPsiCapClass Y n β b k := by
  intro M M' q hM hM' flat pure proper k
  classical
  let A : ℤ → Type 1 := fun j => Stack.rationalChowGroup M.X j
  let B : ℤ → Type 1 := fun j => Stack.rationalChowGroup M'.X j
  let Vn : ∀ j, A j := fun j => Stack.virtualFundamentalClass Y n β j
  let Vn1 : ∀ j, B j := fun j => Stack.virtualFundamentalClass Y (n + 1) β j
  have hForget : ∀ i : Fin n, Nonempty (Stack.ForgettingMarkedSection Y n β hStable i) := by
    intro i
    obtain ⟨σSlice, σ, hlift, hcoh⟩ :=
      Stack.forgettingMarkedSection_exists Y n β hStable i
    exact ⟨⟨σ, σSlice, hlift, hcoh⟩⟩
  let s : ∀ i : Fin n, Stack.ForgettingMarkedSection Y n β hStable i := fun i =>
    Classical.choice (hForget i)
  have hMprop := (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hσ : ∀ i, Stack.IsProperMorphismDMStacks hM hM' (s i).hom := fun i =>
    Stack.properDMStack_hom_isProper hM hM' hMprop (s i).hom
  have hpowers := Stack.forgettingSectionPowers Y n β hStable s hM hM' flat pure hσ
  obtain ⟨hM0, hM'0, flat0, pure0, proper0, hV, _, _⟩ :=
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
  have psi_nat_B : ∀ (i : Fin (n + 1)) (e : ℕ) {a b : ℤ} (h : a = b) (x : B a),
      cast (congrArg B (congrArg (fun l : ℤ => l - (e : ℤ)) h))
        (Stack.stableMapPsiPower Y (n + 1) β i e a x) =
      Stack.stableMapPsiPower Y (n + 1) β i e b (cast (congrArg B h) x) := by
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
  let w : (∀ j, B j) →+ (∀ j, B j) :=
    stableMapPsiPowerStep Y (n + 1) β 0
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
  have hwS : ∀ (i : Fin n) (x : ∀ j, A j), w (S i x) = 0 := by
    intro i x
    funext m
    change stableMapPsiPowerStep Y (n + 1) β 0 (S i x) m = 0
    rw [stableMapPsiPowerStep_apply]
    have hzero : Stack.stableMapPsiPower Y (n + 1) β 0 1 (m + 1)
        (Sk i (m + 1) (x (m + 1))) = 0 :=
      (hpowers i (m + 1) (x (m + 1))).2.1
    change cast (congrArg B (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
        (Stack.stableMapPsiPower Y (n + 1) β 0 1 (m + 1)
          (Sk i (m + 1) (x (m + 1)))) = 0
    rw [hzero]
    exact cast_zero (C := B) (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)
  have hwv : ∀ (i : Fin n) (z : ∀ j, B j), v i (w z) = w (v i z) := by
    intro i z
    exact stableMapPsiPowerStep_comm Y (n + 1) β i.succ 0 z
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
  let L : List (Fin n) :=
    (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  let W : ∀ j, A j := List.foldl (fun a i => u i a) Vn L
  have hfold := descendantDilatonFold u v w Q S hv hs hd hwS hwv L Vn
  have hfold_k := congrFun hfold k
  rw [hQ_V] at hfold_k
  have hLHS_fold :
      List.foldl
        (fun (a : ∀ m : ℤ,
            Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m)
          (i : Fin n) => (stableMapPsiPowerStep Y (n + 1) β i.succ) a)
        (stableMapPsiPowerStep Y (n + 1) β 0
          (fun m => Stack.virtualFundamentalClass Y (n + 1) β m))
        ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k =
      w (Q W) k := by
    simpa only [L, u, v, w, Vn, Vn1, W] using hfold_k
  have hW_eq : W k = descendantPsiCapClass Y n β b k := by
    exact (descendantPsiCapClass_eq_fold Y n β b k).symm
  have hwQ : w (Q W) k =
      cast (congrArg B (show k + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = k by omega))
        (Stack.stableMapPsiPower Y (n + 1) β 0 1 (k + ((1 : ℕ) : ℤ))
          (Stack.rationalChowFlatPullback hM' hM q flat 1 pure k (W k))) := by
    have h1 := stableMapPsiPowerStep_apply Y (n + 1) β 0 (Q W) k
    have h2 := Q_succ W k
    rw [h1, h2]
    dsimp only [P]
    rfl
  rw [descendantPsiCapClass_eq_fold Y (n + 1) β (Fin.cons 1 b) k,
    descendantPsiCapClass_cons_one Y n β b k, hLHS_fold, hwQ]
  rw [Stack.newMarkingCotangentDegree Y n β hStable hM hM' flat pure proper k (W k)]
  exact congrArg (fun z => ((n : ℚ) - 2) • z) hW_eq

end HodgeAtoms

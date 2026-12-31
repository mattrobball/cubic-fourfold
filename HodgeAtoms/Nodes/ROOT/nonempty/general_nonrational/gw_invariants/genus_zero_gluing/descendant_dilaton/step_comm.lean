module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The psi-power steps at distinct markings commute on the rational Chow group family of
`M_{0,n}(Y, β)`: multiplying by one marked cotangent class and then the other is independent
of the order. -/
theorem stableMapPsiPowerStep_comm
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i j : Fin n)
    (x : ∀ m : ℤ, Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :
    stableMapPsiPowerStep Y n β i (stableMapPsiPowerStep Y n β j x) =
      stableMapPsiPowerStep Y n β j (stableMapPsiPowerStep Y n β i x) := by
  classical
  funext m
  let M := Stack.stableMapDMRealization Y n β
  let A : ℤ → Type 1 := fun l => Stack.rationalChowGroup M.X l
  obtain ⟨_, _, hMft, hMdm, hMsep, _⟩ :=
    Stack.stableMapDMRealization_properties.{0} Y n β
  have hDel : HodgeAtoms.IsDeligneMumford (Stack.stableMapDMRealization Y n β).X := hMdm
  let hY : Stack.IsSeparatedDMFiniteType M := ⟨hDel, hMsep, hMft⟩
  let p := Stack.chosenStableMapMarkedCotangentPresentation Y n β hDel
  have cast_trans : ∀ {C : ℤ → Type 1} {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (y : C a),
      cast (congrArg C h2) (cast (congrArg C h1) y) =
        cast (congrArg C (h1.trans h2)) y := by
    intro C a b c h1 h2 y
    cases h1
    cases h2
    rfl
  have cast_proof : ∀ {C : ℤ → Type 1} {a b : ℤ} (h1 h2 : a = b) (x : C a),
      cast (congrArg C h1) x = cast (congrArg C h2) x := by
    intro C a b h1 h2 x
    exact congrArg (fun h => cast (congrArg C h) x) (Subsingleton.elim h1 h2)
  have hpsi_nat (k : Fin n) {r s : ℤ} (h : r = s) (y : A r) :
      Stack.stableMapPsiPower Y n β k 1 s (cast (congrArg A h) y) =
        cast (congrArg A (congrArg (fun l : ℤ => l - ((1 : ℕ) : ℤ)) h))
          (Stack.stableMapPsiPower Y n β k 1 r y) := by
    cases h
    rfl
  let hBig : (((m + 1) + 1) - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = m := by omega
  have hfold2 : ∀ a b : Fin n,
      stableMapPsiPowerStep Y n β a (stableMapPsiPowerStep Y n β b x) m =
        cast (congrArg A hBig)
          (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
            (Stack.stableMapPsiPowerCotangentModule Y n β hDel p a)
            (((m + 1) + 1) - ((1 : ℕ) : ℤ))
            (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
              (Stack.stableMapPsiPowerCotangentModule Y n β hDel p b)
              ((m + 1) + 1) (x ((m + 1) + 1)))) := by
    intro a b
    let hOut : m + 1 - ((1 : ℕ) : ℤ) = m := by omega
    let hIn : ((m + 1) + 1) - ((1 : ℕ) : ℤ) = m + 1 := by omega
    let yb : A (((m + 1) + 1) - ((1 : ℕ) : ℤ)) :=
      Stack.stableMapPsiPower Y n β b 1 ((m + 1) + 1) (x ((m + 1) + 1))
    have houter := stableMapPsiPowerStep_apply Y n β a
      (stableMapPsiPowerStep Y n β b x) m
    have hinner := stableMapPsiPowerStep_apply Y n β b x (m + 1)
    have hstep : stableMapPsiPowerStep Y n β a (stableMapPsiPowerStep Y n β b x) m =
        cast (congrArg A hOut)
          (Stack.stableMapPsiPower Y n β a 1 (m + 1)
            (cast (congrArg A hIn) yb)) := by
      rw [houter, hinner]
    have hpsi_eq :
        Stack.stableMapPsiPower Y n β a 1
            (((m + 1) + 1) - ((1 : ℕ) : ℤ)) yb =
          Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
            (Stack.stableMapPsiPowerCotangentModule Y n β hDel p a)
            (((m + 1) + 1) - ((1 : ℕ) : ℤ))
            (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
              (Stack.stableMapPsiPowerCotangentModule Y n β hDel p b)
              ((m + 1) + 1) (x ((m + 1) + 1))) := by
      dsimp only [yb]
      rw [← firstChernChowOperation_stableMapPsiPowerCotangentModule Y n β hDel p b
        ((m + 1) + 1) (x ((m + 1) + 1))]
      rw [← firstChernChowOperation_stableMapPsiPowerCotangentModule Y n β hDel p a
        (((m + 1) + 1) - ((1 : ℕ) : ℤ))
        (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
          (Stack.stableMapPsiPowerCotangentModule Y n β hDel p b)
          ((m + 1) + 1) (x ((m + 1) + 1)))]
    calc
      stableMapPsiPowerStep Y n β a (stableMapPsiPowerStep Y n β b x) m
          = cast (congrArg A hOut)
              (Stack.stableMapPsiPower Y n β a 1 (m + 1)
                (cast (congrArg A hIn) yb)) := hstep
      _ = cast (congrArg A hOut)
            (cast (congrArg A (congrArg (fun l : ℤ => l - ((1 : ℕ) : ℤ)) hIn))
              (Stack.stableMapPsiPower Y n β a 1
                (((m + 1) + 1) - ((1 : ℕ) : ℤ)) yb)) := by
            rw [hpsi_nat a hIn yb]
      _ = cast (congrArg A hBig)
            (Stack.stableMapPsiPower Y n β a 1
              (((m + 1) + 1) - ((1 : ℕ) : ℤ)) yb) := by
            rw [cast_trans (C := A)
              (congrArg (fun l : ℤ => l - ((1 : ℕ) : ℤ)) hIn) hOut
              (Stack.stableMapPsiPower Y n β a 1
                (((m + 1) + 1) - ((1 : ℕ) : ℤ)) yb)]
      _ = cast (congrArg A hBig)
            (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
              (Stack.stableMapPsiPowerCotangentModule Y n β hDel p a)
              (((m + 1) + 1) - ((1 : ℕ) : ℤ))
              (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β) hY
                (Stack.stableMapPsiPowerCotangentModule Y n β hDel p b)
                ((m + 1) + 1) (x ((m + 1) + 1)))) :=
            congrArg (fun z => cast (congrArg A hBig) z) hpsi_eq
  rw [hfold2 i j, hfold2 j i]
  have hcomm := Stack.firstChernChowOperation_commutativity (K := ℂ)
    (Stack.stableMapDMRealization Y n β) hY
    (Stack.stableMapPsiPowerCotangentModule Y n β hDel p i)
    (Stack.stableMapPsiPowerCotangentModule Y n β hDel p j)
    ((m + 1) + 1) (x ((m + 1) + 1))
  exact congrArg (fun z => cast (congrArg A hBig) z) hcomm
/-- Splitting off the new first marking with cotangent power one from the psi-power fold:
the psi-capped virtual class of `M_{0,n+1}(Y, β)` with exponents `(1, b)` is the fold of the
old shifted markings applied after the first step at marking zero. -/
theorem descendantPsiCapClass_cons_one
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ) :
    List.foldl
      (fun (a : ∀ m : ℤ,
          Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m)
        (i : Fin (n + 1)) => (stableMapPsiPowerStep Y (n + 1) β i) a)
      (fun m => Stack.virtualFundamentalClass Y (n + 1) β m)
      ((List.finRange (n + 1)).flatMap
        (fun i => List.replicate (((Fin.cons 1 b : Fin (n + 1) → ℕ)) i) i)) k =
    List.foldl
      (fun (a : ∀ m : ℤ,
          Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m)
        (i : Fin n) => (stableMapPsiPowerStep Y (n + 1) β i.succ) a)
      (stableMapPsiPowerStep Y (n + 1) β 0
        (fun m => Stack.virtualFundamentalClass Y (n + 1) β m))
      ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k := by
  classical
  let A := fun m : ℤ =>
    Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m
  let init : ∀ m, A m := fun m => Stack.virtualFundamentalClass Y (n + 1) β m
  let step : Fin (n + 1) → (∀ m, A m) →+ (∀ m, A m) :=
    fun i => stableMapPsiPowerStep Y (n + 1) β i
  have hlist :
      (List.finRange (n + 1)).flatMap
          (fun i => List.replicate
            (((Fin.cons 1 b : Fin (n + 1) → ℕ)) i) i) =
        (0 : Fin (n + 1)) ::
          ((List.finRange n).flatMap (fun i => List.replicate (b i) i)).map Fin.succ := by
    rw [List.finRange_succ, List.flatMap_cons]
    have h0 : List.replicate
        (((Fin.cons 1 b : Fin (n + 1) → ℕ)) 0) (0 : Fin (n + 1)) = [0] := by
      simp [Fin.cons_zero]
    rw [h0, List.singleton_append, List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [Fin.cons_succ, List.map_replicate]
  change List.foldl (fun a i => step i a) init
      ((List.finRange (n + 1)).flatMap
        (fun i => List.replicate
          (((Fin.cons 1 b : Fin (n + 1) → ℕ)) i) i)) k =
    List.foldl (fun a i => step i.succ a)
      (step 0 init)
      ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k
  rw [hlist, List.foldl_cons, List.foldl_map]

end HodgeAtoms

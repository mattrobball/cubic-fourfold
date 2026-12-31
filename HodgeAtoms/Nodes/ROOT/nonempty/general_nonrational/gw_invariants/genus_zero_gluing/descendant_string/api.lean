module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.independent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.one
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The one-fold first Chern iterate of a presentation's cotangent module is the first Chern
operation itself (all degree casts reduce). -/
theorem firstChernChowOperationIter_one_apply
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (Stack.stableMapDMRealization Y n β).X)
    (p : Stack.StableMapMarkedCotangentPresentation Y n β hM)
    (i : Fin n) (m : ℤ)
    (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :
    Stack.firstChernChowOperationIter (Stack.stableMapDMRealization Y n β)
        ⟨hM, (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1,
          (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.1⟩
        (Stack.stableMapPsiPowerCotangentModule Y n β hM p i) 1 m x =
      cast (congrArg
        (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
        (show m - 1 = m - ((1 : ℕ) : ℤ) by omega))
        (Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β)
          ⟨hM, (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1,
            (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.1⟩
          (Stack.stableMapPsiPowerCotangentModule Y n β hM p i) m x) := by
  classical
  let M := Stack.stableMapDMRealization Y n β
  let hY : Stack.IsSeparatedDMFiniteType M :=
    ⟨hM, (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1,
      (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.1⟩
  let L := Stack.stableMapPsiPowerCotangentModule Y n β hM p i
  let A := fun l : ℤ => Stack.rationalChowGroup M.X l
  change Stack.firstChernChowOperationIter M hY L 1 m x =
    cast (congrArg A (show m - 1 = m - ((1 : ℕ) : ℤ) by omega))
      (Stack.firstChernChowOperation M hY L m x)
  rw [Stack.firstChernChowOperationIter_one]
  let eIn : m = m - ((0 : ℕ) : ℤ) := by simp
  let eOut : m - ((0 : ℕ) : ℤ) - 1 = m - ((1 : ℕ) : ℤ) := by push_cast; omega
  let eMid : m - 1 = (m - ((0 : ℕ) : ℤ)) - 1 := by push_cast; omega
  let eTarget : m - 1 = m - ((1 : ℕ) : ℤ) := by push_cast; omega
  change cast (congrArg A eOut)
      (Stack.firstChernChowOperation M hY L (m - ((0 : ℕ) : ℤ))
        (cast (congrArg A eIn) x)) =
    cast (congrArg A eTarget)
      (Stack.firstChernChowOperation M hY L m x)
  rw [← HodgeAtoms.Stack.rationalChowReindex_apply (X := M.X) eIn x]
  rw [Stack.firstChernChowOperation_reindex (Y := M) (hY := hY) (L := L) eIn eMid x]
  have hcast_reindex : ∀ {a b c : ℤ} (e : b = c) (h1 : a = b) (h2 : a = c)
      (y : Stack.rationalChowGroup M.X a),
      cast (congrArg A e)
          (HodgeAtoms.Stack.rationalChowReindex (X := M.X) h1 y) =
        HodgeAtoms.Stack.rationalChowReindex (X := M.X) h2 y := by
    intro a b c e h1 h2 y
    cases h1
    cases e
    cases h2
    simp only [HodgeAtoms.Stack.rationalChowReindex_rfl]
    rfl
  calc
    cast (congrArg A eOut)
        (HodgeAtoms.Stack.rationalChowReindex (X := M.X) eMid
          (Stack.firstChernChowOperation M hY L m x))
      = HodgeAtoms.Stack.rationalChowReindex (X := M.X) eTarget
          (Stack.firstChernChowOperation M hY L m x) :=
        hcast_reindex eOut eMid eTarget _
    _ = cast (congrArg A eTarget)
          (Stack.firstChernChowOperation M hY L m x) :=
        (HodgeAtoms.Stack.cast_eq_rationalChowReindex eTarget _).symm

/-- The first Chern operation of any presentation's cotangent module is the stable-map
cotangent power `stableMapPsiPower`. -/
theorem firstChernChowOperation_stableMapPsiPowerCotangentModule
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (Stack.stableMapDMRealization Y n β).X)
    (p : Stack.StableMapMarkedCotangentPresentation Y n β hM)
    (i : Fin n) (m : ℤ)
    (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :
    Stack.firstChernChowOperation (Stack.stableMapDMRealization Y n β)
        ⟨hM, (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1,
          (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.1⟩
        (Stack.stableMapPsiPowerCotangentModule Y n β hM p i) m x =
      Stack.stableMapPsiPower Y n β i 1 m x := by
  classical
  let M := Stack.stableMapDMRealization Y n β
  let hY : Stack.IsSeparatedDMFiniteType M :=
    ⟨hM, (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1,
      (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.1⟩
  let L := Stack.stableMapPsiPowerCotangentModule Y n β hM p i
  rw [Stack.stableMapPsiPower_eq.{0, 0} Y n β hM i 1 m]
  rw [Stack.stableMapPsiPower_independent Y n β hM hY
      (Stack.chosenStableMapMarkedCotangentPresentation Y n β hM) p i 1 m]
  change Stack.firstChernChowOperation M hY L m x =
    Stack.firstChernChowOperationIter M hY L 1 m x
  rw [firstChernChowOperationIter_one_apply Y n β hM p i m x]
  rfl

/-- The psi-capped virtual class is the fold of the psi-power steps along the markings. -/
theorem descendantPsiCapClass_eq_fold
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ) :
    descendantPsiCapClass Y n β b k =
      List.foldl
        (fun (a : ∀ m : ℤ,
            Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m)
          (i : Fin n) => (stableMapPsiPowerStep Y n β i) a)
        (fun m => Stack.virtualFundamentalClass Y n β m)
        ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k := by
  classical
  let M := Stack.stableMapDMRealization Y n β
  let A := fun m : ℤ => Stack.rationalChowGroup M.X m
  obtain ⟨_, _, hMft, hMdm, hMsep, _⟩ :=
    Stack.stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧
      Stack.dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack M := ⟨hMdm, hMsep, hMft⟩
  let p : Stack.StableMapMarkedCotangentPresentation Y n β hMdm :=
    Stack.chosenStableMapMarkedCotangentPresentation Y n β hMdm
  let capP (i : Fin n) (m : ℤ) : A m →ₗ[ℚ] A (m - 1) := by
    letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
        (Stack.stableMapPsiPowerCotangentModule Y n β hMdm p i) :=
      Stack.stableMapPsiPowerCotangentModule_isInvertible Y n β hMdm p i
    exact Stack.firstChernChowOperation M hM
      (Stack.stableMapPsiPowerCotangentModule Y n β hMdm p i) m
  let stepP : Fin n → (∀ m, A m) → (∀ m, A m) := fun i x m =>
    cast (congrArg A (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
      (capP i (m + 1) (x (m + 1)))
  have hpsi : descendantPsiCapClass Y n β b k =
      List.foldl (fun (a : ∀ m, A m) (i : Fin n) => stepP i a)
        (fun m => Stack.virtualFundamentalClass Y n β m)
        ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k := by
    unfold descendantPsiCapClass
    dsimp only
    rfl
  rw [hpsi]
  have hfold_congr : ∀ (f g : Fin n → (∀ m, A m) → (∀ m, A m))
      (hfg : ∀ i x, f i x = g i x)
      (l : List (Fin n)) (init : ∀ m, A m),
      List.foldl (fun a i => f i a) init l =
        List.foldl (fun a i => g i a) init l := by
    intro f g hfg l
    induction l with
    | nil => intro init; rfl
    | cons i t ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, hfg i init]
      exact ih (g i init)
  refine congrFun (hfold_congr stepP (fun i => stableMapPsiPowerStep Y n β i) ?_
    ((List.finRange n).flatMap (fun i => List.replicate (b i) i))
    (fun m => Stack.virtualFundamentalClass Y n β m)) k
  intro i x
  funext m
  dsimp only [stepP, capP]
  rw [firstChernChowOperation_stableMapPsiPowerCotangentModule Y n β hMdm p i (m + 1)
    (x (m + 1))]
  rfl

/-- Dropping the new first marking (whose exponent is zero) from the psi-power fold leaves
the psi-power fold of the old markings. -/
theorem descendantPsiCapClass_cons_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ) :
    List.foldl
      (fun (a : ∀ m : ℤ,
          Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m)
        (i : Fin (n + 1)) => (stableMapPsiPowerStep Y (n + 1) β i) a)
      (fun m => Stack.virtualFundamentalClass Y (n + 1) β m)
      ((List.finRange (n + 1)).flatMap
        (fun i => List.replicate
          (((Fin.cons 0 b : Fin (n + 1) → ℕ)) i) i)) k =
    List.foldl
      (fun (a : ∀ m : ℤ,
          Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X m)
        (i : Fin n) => (stableMapPsiPowerStep Y (n + 1) β i.succ) a)
      (fun m => Stack.virtualFundamentalClass Y (n + 1) β m)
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
            (((Fin.cons 0 b : Fin (n + 1) → ℕ)) i) i) =
        ((List.finRange n).flatMap (fun i => List.replicate (b i) i)).map Fin.succ := by
    rw [List.finRange_succ, List.flatMap_cons]
    have h0 : List.replicate
        (((Fin.cons 0 b : Fin (n + 1) → ℕ)) 0) (0 : Fin (n + 1)) = [] := by
      simp [Fin.cons_zero]
    rw [h0, List.nil_append, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [Fin.cons_succ, List.map_replicate]
  change List.foldl (fun a i => step i a) init
      ((List.finRange (n + 1)).flatMap
        (fun i => List.replicate
          (((Fin.cons 0 b : Fin (n + 1) → ℕ)) i) i)) k =
    List.foldl (fun a i => step i.succ a) init
      ((List.finRange n).flatMap (fun i => List.replicate (b i) i)) k
  rw [hlist, List.foldl_map]

end HodgeAtoms

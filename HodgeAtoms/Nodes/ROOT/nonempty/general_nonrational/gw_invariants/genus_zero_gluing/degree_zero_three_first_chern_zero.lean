module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The clean half of G4: if the first Chern operation of the marked cotangent line
`stableMapPsiPowerCotangentModule` of the chosen presentation at the last marking for
`n = 3, β = 0` is zero, then the degree-zero descendant correlator with three markings
and positive power `b` at the last marking (zero at the other two) is zero. -/
theorem degreeZero_descendantCorrelators_three_zero_of_firstChern_zero
    (Y : SmoothProjectiveComplexVariety)
    (hzero : ∀ (m : ℤ)
      (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m),
      @Stack.firstChernChowOperation ℂ _ (Stack.stableMapDMRealization Y 3 0)
        ⟨(Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1,
         (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.2.1,
         (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.1⟩
        (Stack.stableMapPsiPowerCotangentModule Y 3 0
          (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
          (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
            (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1)
          (Fin.last 2))
        (Stack.stableMapPsiPowerCotangentModule_isInvertible Y 3 0
          (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
          (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
            (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1)
          (Fin.last 2))
        m x = 0) :
    ∀ (b : ℕ), 1 ≤ b → ∀ γ : Fin 3 → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r),
      (descendantCorrelators Y 3 (fun i => if i = Fin.last 2 then b else 0)).1 0 γ = 0 := by
  intro b hb γ
  classical
  let b' : Fin 3 → ℕ := fun i => if i = Fin.last 2 then b else 0
  change (descendantCorrelators Y 3 b').1 0 γ = 0
  have hpsi_zero : ∀ (m : ℤ)
      (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m),
      Stack.stableMapPsiPower Y 3 0 (Fin.last 2) 1 m x = 0 := by
    intro m x
    have h0 := hzero m x
    have h1 := firstChernChowOperation_stableMapPsiPowerCotangentModule Y 3 0
      (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
      (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
        (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1)
      (Fin.last 2) m x
    rw [← h1]
    exact h0
  have hstep_last : ∀ (x : ∀ m : ℤ,
      Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m),
      stableMapPsiPowerStep Y 3 0 (Fin.last 2) x = 0 := by
    intro x
    funext m
    rw [stableMapPsiPowerStep_apply]
    rw [hpsi_zero (m + 1) (x (m + 1))]
    have hcast_zero : ∀ {a d : ℤ} (h : a = d),
        cast (congrArg
          (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X l) h)
          (0 : Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X a) = 0 := by
      intro a d h
      cases h
      rfl
    exact hcast_zero (a := m + 1 - ((1 : ℕ) : ℤ)) (d := m)
      (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)
  have hcap_zero : ∀ k : ℤ, descendantPsiCapClass Y 3 0 b' k = 0 := by
    intro k
    rw [descendantPsiCapClass_eq_fold]
    let L : List (Fin 3) :=
      (List.finRange 3).flatMap (fun i => List.replicate (b' i) i)
    change List.foldl
      (fun (a : ∀ m : ℤ,
          Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m)
        (i : Fin 3) => stableMapPsiPowerStep Y 3 0 i a)
      (fun m => Stack.virtualFundamentalClass Y 3 0 m) L k = 0
    have hall : ∀ i ∈ L, i = Fin.last 2 := by
      intro i hi
      dsimp only [L] at hi ⊢
      rw [List.mem_flatMap] at hi
      obtain ⟨j, hj, hij⟩ := hi
      rw [List.mem_replicate] at hij
      obtain ⟨hbj, heq⟩ := hij
      by_contra hne
      have hjne : j ≠ Fin.last 2 := fun h => hne (heq.trans h)
      have hzero_j : b' j = 0 := by
        dsimp only [b']
        rw [ite_eq_right hjne]
      exact hbj hzero_j
    have hmem : Fin.last 2 ∈ L := by
      dsimp only [L]
      apply List.mem_flatMap_of_mem (List.mem_finRange (Fin.last 2))
      have hblast : b' (Fin.last 2) = b := by
        dsimp only [b']
        simp
      rw [hblast]
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    have hne : L ≠ [] := by
      intro hnil
      rw [hnil] at hmem
      cases hmem
    have hfold_zero_all : ∀ (l : List (Fin 3)),
        (∀ i ∈ l, i = Fin.last 2) →
        List.foldl
          (fun (a : ∀ m : ℤ,
              Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m)
            (i : Fin 3) => stableMapPsiPowerStep Y 3 0 i a)
          (0 : ∀ m : ℤ,
            Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m) l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons i rest ih =>
        rw [List.foldl_cons]
        have hi : i = Fin.last 2 := hl i (by simp)
        rw [hi, hstep_last 0]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
    have hLfold : List.foldl
        (fun (a : ∀ m : ℤ,
            Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m)
          (i : Fin 3) => stableMapPsiPowerStep Y 3 0 i a)
        (fun m => Stack.virtualFundamentalClass Y 3 0 m) L = 0 := by
      obtain ⟨i, rest, hL⟩ := List.exists_cons_of_ne_nil hne
      rw [hL, List.foldl_cons]
      have hi : i = Fin.last 2 := hall i (by rw [hL]; simp)
      rw [hi]
      rw [hstep_last (fun m => Stack.virtualFundamentalClass Y 3 0 m)]
      exact hfold_zero_all rest (fun j hj => hall j (by rw [hL]; simpa using List.mem_cons_of_mem i hj))
    have hcongr := congrFun hLfold k
    simpa using hcongr
  have hcycle_zero : descendantEvaluationCycle Y 3 0 b' = 0 := by
    classical
    letI : SmoothOfRelativeDimension
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
    rw [descendantEvaluationCycle_eq Y 3 0 b']
    dsimp only
    simp only [hcap_zero, map_zero]
  have hmatch {A : Type} (z : ℤ) (x : A)
      (F : ∀ k : ℕ, z = Int.ofNat k → A → ℚ)
      (hF : ∀ k (h : z = Int.ofNat k), F k h x = 0) :
      (match h : z with
        | Int.negSucc _ => fun _ => (0 : ℚ)
        | Int.ofNat k => F k h) x = 0 := by
    match z with
    | Int.negSucc _ => rfl
    | Int.ofNat k => exact hF k rfl
  unfold descendantCorrelators
  dsimp only
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap)
  apply hmatch _ γ _
  intro k hk
  have hYnProps := schemePower_projective_integral Y 3
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over 3).left := hYnProps.1
  letI : IsLocallyNoetherian (schemePower Y.over 3).left := hYnProps.2.1
  letI : IsProjective (schemePower Y.over 3).hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType (schemePower Y.over 3).hom := hYnProps.2.2.2.1
  letI : IsSeparated (schemePower Y.over 3).hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact (schemePower Y.over 3).hom := hYnProps.2.2.2.2.2
  letI : (schemePower Y.over 3).left.Over (Spec (.of ℂ)) :=
    ⟨(schemePower Y.over 3).hom⟩
  letI : LocallyOfFiniteType ((schemePower Y.over 3).left ↘ Spec (.of ℂ)) :=
    hYnProps.2.2.2.1
  have hmp0 : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ)),
      (congrArg (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
        | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
            (TopCat.of (ComplexPoint (schemePower Y.over 3))) (2 * mm)
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) hz).mp
      (0 : (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
        | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
            (TopCat.of (ComplexPoint (schemePower Y.over 3))) (2 * mm)
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) z) = 0 := by
    intro z m hz
    subst hz
    rfl
  simp only [hcycle_zero, map_zero]
  convert map_zero _ using 2
  exact hmp0 _ _ hk
  infer_instance

end HodgeAtoms

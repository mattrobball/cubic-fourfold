module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.«def».qrr_flow.psi_commute
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_fold

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The homogeneous iterates assemble to powers of the degree-one operator. -/
theorem qrrFlowGRRPsiPower (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (e : ℕ) :
    stableMapPsiPowerTotal Y n β i e = stableMapPsiPowerTotal Y n β i 1 ^ e := by
  let M := stableMapDMRealization Y n β
  let hM := stableMapDMRealization_dm Y n β
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let L := stableMapPsiPowerCotangentModule Y n β hM.1 p i
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) L :=
    stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 p i
  apply DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [stableMapPsiPowerTotal_lof, stableMapPsiPower_eq.{0, 0} Y n β hM.1 i e m]
  refine firstChernChowOperationIter_lof.{0} M hM L (stableMapPsiPowerTotal Y n β i 1)
    ?_ e m x
  intro d z
  rw [stableMapPsiPowerTotal_lof]
  congr 1
  exact (firstChernChowOperation_stableMapPsiPowerCotangentModule Y n β hM.1 p i d z).symm

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- On the total Chow group of the actual first-mark forgetful morphism,
the new cotangent power kills collisions and the old cotangent powers
transport with a single correction for each old marking. -/
theorem qrrFlowGRRMarkedClass (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (stable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, ForgettingMarkedSection Y n β stable i) :
    let M := stableMapDMRealization Y n β
    let N := stableMapDMRealization Y (n+1) β
    let q := (actualStabilizationStableRange Y n β stable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hN : IsSeparatedDMFiniteType N)
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hM hN (s i).hom)
      (j : ℕ) (b : Fin n → ℕ) (x : CH[M]),
    let Q : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m + ((1 : ℕ) : ℤ))).comp (rationalChowFlatPullback hN hM q flat 1 pure m)
    let S (i : Fin n) : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN (s i).hom (hs i))
    let P := fun c : Fin n → ℕ =>
      ((List.finRange n).map fun i => stableMapPsiPowerTotal Y n β i (c i)).prod
    let P' := ((List.finRange (n+1)).map fun i =>
      stableMapPsiPowerTotal Y (n+1) β i (Fin.cons (α := fun _ => ℕ) j b i)).prod
    stableMapPsiPowerTotal Y (n+1) β 0 j (Q (P b x)) -
        (if 1 ≤ j then ∑ i, S i (stableMapPsiPowerTotal Y n β i (j-1) (P b x)) else 0) =
      P' (Q x) -
        ∑ i, if 1 ≤ b i + j then S i (P (Function.update b i (b i + j - 1)) x) else 0 := by
  intro M N q hM hN flat pure hs j b x Q S P P'
  let u (i : Fin n) := stableMapPsiPowerTotal Y n β i 1
  let v (i : Fin n) := stableMapPsiPowerTotal Y (n+1) β i.succ 1
  let L := stableMapPsiPowerTotal Y (n+1) β 0 1
  have hp := forgettingSectionPowers Y n β stable s hM hN flat pure hs
  have hv (i : Fin n) : (v i).comp Q = Q.comp (u i) + S i := by
    apply DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
    have he := (hp i m z).2.2.2 1 le_rfl
    dsimp only at he
    have hh := congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup N.X)
      (m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))) he
    rw [map_add, directSum_lof_cast (by omega), directSum_lof_cast (by omega)] at hh
    have hz := stableMapPsiPowerTotal_lof Y n β i (1-1) m z
    rw [qrrFlowGRRPsiPower, Nat.sub_self, pow_zero, one_apply_eq_self] at hz
    have hz' := congrArg (S i) hz
    dsimp only [S] at hz'
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
      LinearMap.comp_apply] at hz'
    simp only [u, v, Q, S, LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof]
    rw [stableMapPsiPowerTotal_lof Y (n+1), stableMapPsiPowerTotal_lof Y n,
      DirectSum.toModule_lof, LinearMap.comp_apply]
    exact hh.trans (congrArg (_ + ·) hz'.symm)
  have hzero (i : Fin n) : (v i).comp (S i) = 0 ∧ L.comp (S i) = 0 := by
    constructor
    · apply DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
      simp only [v, S, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply]
      rw [stableMapPsiPowerTotal_lof, (hp i m z).1, map_zero]
    · apply DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
      simp only [L, S, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply]
      rw [stableMapPsiPowerTotal_lof, (hp i m z).2.1, map_zero]
  have hd (i k : Fin n) (hne : k ≠ i) : (v k).comp (S i) = (S i).comp (u k) := by
    apply DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
    simp only [v, u, S, LinearMap.comp_apply, DirectSum.toModule_lof]
    rw [stableMapPsiPowerTotal_lof Y (n+1), stableMapPsiPowerTotal_lof Y n,
      DirectSum.toModule_lof, LinearMap.comp_apply, (hp i m z).2.2.1 k hne]
  have eq := qrrFlowGRRMarkingFold u v Q S L
    (fun i k => stableMapPsiPowerTotal_commute Y n β i k 1 1)
    (fun i z => LinearMap.congr_fun (hv i) z)
    (fun i z => LinearMap.congr_fun (hzero i).1 z)
    (fun i k h z => LinearMap.congr_fun (hd i k h) z)
    (fun i z => LinearMap.congr_fun (hzero i).2 z) j b x
  simpa only [P, P', List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
    Fin.cons_zero, Fin.cons_succ, List.prod_cons, mul_apply_eq_comp, u, v, L,
    ← qrrFlowGRRPsiPower] using eq

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The virtual cycle dimension `(dim Y) + c₁(β) + n - 3 - |b|` of the fixed-class
descendant correlator, with `dim Y` the relative dimension chosen from
`smoothProjectiveComplexVariety` smoothness. -/
@[blueprint "HodgeAtoms.descendantCycleDim"]
noncomputable def descendantCycleDim (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) : ℤ := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  exact (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3 -
    ∑ i, (b i : ℤ)

/-- The rational cycle class in `H_{2k}` of the descendant evaluation cycle, when the
cycle dimension `descendantCycleDim Y n b β` equals `k`. -/
@[blueprint "HodgeAtoms.descendantCycleClass"]
noncomputable def descendantCycleClass (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : ℕ) (h : descendantCycleDim Y n b β = Int.ofNat k) :
    AlgebraicTopology.Singular.Homology ℚ
      (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k) := by
  have hYnProps := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
  letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
  letI : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    hYnProps.2.2.2.1
  simpa only [h] using
    projectiveCycleClass (schemePower Y.over n) (descendantCycleDim Y n b β)
      (descendantEvaluationCycle Y n β b)

/-- At cycle dimension `k`, the fixed-class rational descendant correlator is the rational
Kronecker pairing of the degree `2k` external cup product with the descendant cycle class. -/
@[blueprint "HodgeAtoms.descendantCorrelators_one_apply_ofNat"]
theorem descendantCorrelators_one_apply_ofNat
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (k : ℕ) (h : descendantCycleDim Y n b β = Int.ofNat k) :
    (descendantCorrelators Y n b).1 β α =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
        (DirectSum.component ℚ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
          (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α))
        (descendantCycleClass Y n b β k h) := by
  classical
  unfold descendantCorrelators
  dsimp only
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hcyc : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i : Fin n, (b i : ℤ) =
      descendantCycleDim Y n b β := rfl
  have hmatch : ∀ {A : Type} (z : ℤ) (x : A) (F : ∀ k : ℕ, z = Int.ofNat k → A → ℚ) (t : ℚ),
      (∀ (k : ℕ) (hk : z = Int.ofNat k), F k hk x = t) → 0 ≤ z →
      (match hk : z with
        | Int.negSucc _ => fun _ => (0 : ℚ)
        | Int.ofNat k => F k hk) x = t := by
    intro A z x F t hF hz
    match z with
    | Int.negSucc m => exfalso; have h0 := Int.negSucc_lt_zero m; omega
    | Int.ofNat k => exact hF k rfl
  refine hmatch _ α _ _ ?_ ?_
  · intro k' hk'
    have hkk : k' = k := by
      have h' : Int.ofNat k' = Int.ofNat k := hk'.symm.trans (hcyc.trans h)
      have h'' : (k' : ℤ) = (k : ℤ) := h'
      omega
    subst hkk
    rfl
  · rw [hcyc, h]; exact Int.natCast_nonneg k

/-- When the cycle dimension is negative, the fixed-class rational descendant correlator
vanishes. -/
@[blueprint "HodgeAtoms.descendantCorrelators_one_apply_neg"]
theorem descendantCorrelators_one_apply_neg
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (hneg : descendantCycleDim Y n b β < 0) :
    (descendantCorrelators Y n b).1 β α = 0 := by
  classical
  unfold descendantCorrelators
  dsimp only
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hcyc : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i : Fin n, (b i : ℤ) =
      descendantCycleDim Y n b β := rfl
  have hmatch : ∀ {A : Type} (z : ℤ) (x : A) (F : ∀ k : ℕ, z = Int.ofNat k → A → ℚ),
      (∀ (k : ℕ) (hk : z = Int.ofNat k), F k hk x = 0) →
      (match hk : z with
        | Int.negSucc _ => fun _ => (0 : ℚ)
        | Int.ofNat k => F k hk) x = 0 := by
    intro A z x F hF
    match z with
    | Int.negSucc m => rfl
    | Int.ofNat k => exact hF k rfl
  refine hmatch _ α _ ?_
  intro k' hk'
  exfalso
  have h1 : (0 : ℤ) ≤ Int.ofNat k' := Int.natCast_nonneg k'
  omega

end HodgeAtoms

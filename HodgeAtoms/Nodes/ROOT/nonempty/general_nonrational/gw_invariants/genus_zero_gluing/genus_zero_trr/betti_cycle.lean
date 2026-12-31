module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.betti_chow_class
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology.Singular
open Stacks.WeilCohomology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BettiWeil Chow.StacksHomotopyBridge

set_option backward.isDefEq.respectTransparency false

/-- Evaluating an inhomogeneous class against a cap picks out the complementary component. -/
@[blueprint "HodgeAtoms.trrBetti_cap"]
theorem trrBetti_cap (T : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (μ : Homology ℚ T n) :
    let H := fun i => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) i)
    ∀ (a : H p) (x : ⨁ i, H i),
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ q (x q)).hom
        (((T.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom p q n h a)).hom μ) =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n
        ((DirectSum.of H p a * x) n)).hom μ := by
  subst n
  intro H a x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, DirectSum.add_apply, DirectSum.add_apply, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  | of m b =>
    rw [DirectSum.of_mul_of]
    by_cases hm : m = q
    · subst m
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      have he := T.singularCupPairing_eq_singularKronecker_singularCapLinearMap ℚ
        (show p + q = p + q from rfl) μ a b
      rw [TopCat.singularCupPairing_apply, TopCat.singularCapLinearMap_apply] at he
      exact he.symm
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm),
        DirectSum.of_eq_of_ne _ _ _ (show p + q ≠ p + m by omega)]
      simp

/-- An integral Chow input has a Betti Weil class which realizes its total pairing
against arbitrary insertions by ordinary cup product on the fundamental class. -/
@[blueprint "HodgeAtoms.trrBetti_cycle"]
theorem trrBetti_cycle (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsLocallyNoetherian X.obj.left]
    [IsProjective X.obj.hom] [LocallyOfFiniteType (X.obj.left ↘ Spec (.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.obj.hom] [Smooth X.obj.hom] (c k : ℕ)
    (h : 2 * c + 2 * k = 2 * m)
    (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ)) :
    ∃ u : bettiNatPiece X (2 * c),
      bettiWeil.toWeilData.cycleClass X c
          (chowGroupToCodimension X.obj.hom k c (tauCeti_chowEquiv X.obj.hom k x)) =
        bettiToTw X (2 * c) (2 * c) (by push_cast; rfl) c u ∧
      ∀ A : ⨁ n, bettiNatPiece X n,
        totalMixedKroneckerPairing ℚ (bettiSpace X) A
          (projectiveCycleClassTotal X.obj (Int.ofNat k) (1 ⊗ₜ[ℤ] x)) =
        ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
          ((DirectSum.of (bettiNatPiece X) (2 * c) u * A) (2 * m))).hom
          (rationalFundamentalClass m X.obj) := by
  obtain ⟨u, hu, hcap⟩ := exists_cycleClass_eq_and_cap_eq X m c k h x
  refine ⟨u, hu, fun A => ?_⟩
  change _ = projectiveCycleClass X.obj (Int.ofNat k) (1 ⊗ₜ[ℤ] x) at hcap
  rw [(projectiveCycleClassTotal_apply X.obj).1 k, totalMixedKroneckerPairing_lof_snd,
    mixedKroneckerPairing_rat_apply, ← hcap]
  exact trrBetti_cap _ _ _ _ h _ u A

end HodgeAtoms

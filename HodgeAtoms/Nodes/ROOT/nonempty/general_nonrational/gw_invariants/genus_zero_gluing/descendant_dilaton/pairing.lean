module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Inserting the unit at the new first marking with cotangent power one does not change the
virtual cycle dimension of descendant invariants. -/
theorem descendantCycleDim_cons_one
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) :
    descendantCycleDim Y (n + 1) (Fin.cons 1 b) β = descendantCycleDim Y n b β := by
  rw [HodgeAtoms.descendantCycleDim_eq, HodgeAtoms.descendantCycleDim_eq]
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The descendant pairing is `ℚ`-linear in the rational Chow class: scaling the Chow
class by a rational number scales the pairing by the same number. -/
theorem descendantPairing_smul
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (c : ℚ)
    (z : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X (d : ℤ)) :
    descendantPairing Y n β d γ (c • z) = c * descendantPairing Y n β d γ z := by
  rw [HodgeAtoms.descendantPairing_eq, HodgeAtoms.descendantPairing_eq]
  have hYnProps := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
  letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
  letI : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType (schemePower Y.over n).hom := hYnProps.2.2.2.1
  letI : IsSeparated (schemePower Y.over n).hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact (schemePower Y.over n).hom := hYnProps.2.2.2.2.2
  letI : (schemePower Y.over n).left.Over (Spec (.of ℂ)) :=
    ⟨(schemePower Y.over n).hom⟩
  letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    hYnProps.2.2.2.1
  have lTensor_smul :
      ∀ (x : Stack.rationalChowGroup
        (Stack.schemeStack (schemePower Y.over n).left) (d : ℤ)),
        LinearMap.lTensor ℚ
            (Stack.chowGroupSchemeStackHom ℂ
              (schemePower Y.over n).left (d : ℤ)).toIntLinearMap
            (c • x) =
          c • LinearMap.lTensor ℚ
            (Stack.chowGroupSchemeStackHom ℂ
              (schemePower Y.over n).left (d : ℤ)).toIntLinearMap x := by
    intro x
    change (LinearMap.baseChange ℚ
        (Stack.chowGroupSchemeStackHom ℂ
          (schemePower Y.over n).left (d : ℤ)).toIntLinearMap)
        (c • x) = c • (LinearMap.baseChange ℚ
        (Stack.chowGroupSchemeStackHom ℂ
          (schemePower Y.over n).left (d : ℤ)).toIntLinearMap) x
    exact map_smul _ c x
  have hE : Stack.evaluationCycleClass Y n β d (c • z) =
      c • Stack.evaluationCycleClass Y n β d z := by
    unfold Stack.evaluationCycleClass
    dsimp only
    rw [map_smul]
    rw [lTensor_smul]
    rw [map_smul]
  rw [hE, map_smul, smul_eq_mul]

end HodgeAtoms

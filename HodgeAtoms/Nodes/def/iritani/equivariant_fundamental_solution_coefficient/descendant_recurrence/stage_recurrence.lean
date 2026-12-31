module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_recurrence_of_lines
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_word_of_lines
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.generic_tests
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor_flat
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic

public noncomputable section

open TauCeti.AlgebraicGeometry

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On every geometric finite Borel stage the descendant coefficients with cotangent classes at the
last mark satisfy one homogeneous relation, the same for all stages, insertions and exponents. -/
@[blueprint "stage_descendant_homogeneous_recurrence"]
theorem stageDescendantCoefficient_homogeneousRecurrence
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (_hn : 0 < n) (d : effectiveNumericalCurveClasses Y.structureMap) :
    ∃ (D e : ℕ) (c : ℕ → ℂ), c D ≠ 0 ∧
      ∀ (s : ℕ) (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c))) →
        ∀ (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ),
          ∑ j ∈ Finset.range (D + 1), c j •
            ((borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ (e + (D - j)) *
              cohomologyInvTotal (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) stage
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) (fun i => if i.val + 1 = n then k + j else 0))) = 0 := by
  apply stageDescendantCoefficient_homogeneousRecurrence_of_generic_lines Y _action n _hn d
  intro hT split c X₀ Q q P hP L C hC hirr
  let _ := splitTorus_isAffineHom (K := ℂ) 1
  let _ := splitTorus_flat (K := ℂ) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := ℂ) 1
  let _ := splitTorus_smooth (k := ℂ) 1
  let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
  let R := stackActionQuotient T X₀.stack X₀.action
  obtain ⟨k, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian T X₀.stack X₀.action
  obtain ⟨hs, hu⟩ := trivialTorsorMap_isRepresentableWith T t ht
  obtain ⟨-, hop, -⟩ := stackActionQuotient_unit_points_continuous_open_surjective
    T X₀.stack X₀.action X₀.isDM.1 k t sq ht
  obtain ⟨V, hV⟩ := exists_integralClosedSubstack_of_quotient_irreducible
    ℂ 1 X₀.stack X₀.action X₀.isDM k t sq ht C hC hirr
  have hr := isStableMapQuotientMarkedLine_rank_one Y T hT n c.val.2 (𝟙 T) _ P hP
  exact exists_generic_twist_integral_tests M R k q.left t sq ht V C hV P hr
    (isRepresentableWith_fst_of_isTwoCartesian sq hs)
    (isRepresentableWith_fst_of_isTwoCartesian sq hu) hop hC

end HodgeAtoms

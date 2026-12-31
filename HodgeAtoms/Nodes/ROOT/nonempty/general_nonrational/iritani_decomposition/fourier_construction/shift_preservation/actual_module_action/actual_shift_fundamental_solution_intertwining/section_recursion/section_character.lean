module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_divisor
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.stage.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Forgetting the loop action on a degree-two bulk lift gives the class
induced by the classifying map of the Seidel bundle. -/
theorem seidelBulkLift_fibre_class {k : ℤ} (hk : k = -1 ∨ k = 1)
    {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (a b : ℤ) :
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
    let h := DirectSum.of (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j : Type)) 2 ξ
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion (ComplexPoint E.variety.over) 2) 2).hom
      (torusBorelOneParameterRestriction a b (ComplexPoint E.variety.over)
        (E.classes (seidelBulkLift k (ComplexPoint Y.over) h)) 2) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (E.toBorel φ hφ) 2).hom ξ := by
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
  let h := DirectSum.of (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j : Type)) 2 ξ
  let X := ComplexPoint E.variety.over
  let F := ComplexPoint Y.over
  let z := seidelBulkLift k F h
  let u : TorusVectors Bool 0 := fun _ =>
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (0 + 1) → ℂ); simp⟩
  let v : TorusVectors Bool 2 := fun i => padNonzero (show 0 ≤ 2 by decide) (u i)
  let j : TopCat.of X ⟶ torusBorelApproximation Bool X 2 :=
    TopCat.ofHom ⟨fun y => TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  let l : TopCat.of X ⟶ torusBorelApproximation Bool (SeidelSpace k F) 0 :=
    TopCat.ofHom ⟨fun y => TauCeti.BalancedProduct.mk (Bool → ℂˣ) u (E.points.symm y),
      continuous_quotient_mk'.comp (continuous_const.prodMk E.points.symm.continuous)⟩
  let i := torusBorelInclusion Bool (SeidelSpace k F) (show 0 ≤ 2 by decide)
  letI := seidelSpaceAction_continuousSMul k F
  have e := torusBorelPullback_fibre (MonoidHom.id (Bool → ℂˣ)) continuous_id
    (show C(X,SeidelSpace k F) from ⟨E.points.symm, E.points.symm.continuous⟩)
    (fun t y => E.points.symm_apply_apply (t • E.points.symm y)) z v v j (l ≫ i)
    (fun _ => rfl) (fun y => torusBorelInclusion_mk _ u (E.points.symm y))
  rw [ordinaryCohomologyPullback_comp_stage, torusBorelCohomology_pullback_inclusion] at e
  refine (seidelOneParameter_fibre a b X (E.classes z) v j (fun _ => rfl)).trans ?_
  rw [E.classes_apply, e]
  letI := unitTorusAction F
  obtain ⟨ψ,hψ,g,hg,eg⟩ := seidelBulkStageFormula k F hk h u
  have el : (l ≫ g) ≫ unitTorusBorelMap F 2 = E.toBorel ψ hψ := by
    ext y
    obtain ⟨w,rfl⟩ := E.points.surjective y
    obtain ⟨p,q,rfl⟩ := seidelSpace_exists_mk k F w
    change (unitTorusBorelMap F 2).hom (g (TauCeti.BalancedProduct.mk (Bool → ℂˣ) u
      (E.points.symm (E.points (seidelMk k p q))))) = E.toBorel ψ hψ (E.points (seidelMk k p q))
    rw [E.points.symm_apply_apply, hg, unitTorusBorelMap_mk, E.toBorel_apply_seidelMk]
  unfold z
  rw [eg, ← ordinaryCohomologyPullback_comp_stage, unitTorusBorelComparison_stage,
    ← ordinaryCohomologyPullback_comp_stage, el, ordinaryCohomologyPullback_apply,
    borelStageRestriction_self_component, E.toBorel_two_independent ψ φ hψ hφ]
  unfold h
  rw [DirectSum.of_eq_same]

end HodgeAtoms

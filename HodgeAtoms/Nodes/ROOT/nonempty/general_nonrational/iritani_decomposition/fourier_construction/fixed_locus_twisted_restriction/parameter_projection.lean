module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_relation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_pushforward
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Capping a mixed cycle by the evaluation pullback of the parameter line
multiplies its integral by the restricted parameter. -/
theorem bigJFixed_parameter_projection
    (s dP : ℕ)
    [hHaus : T2Space (borelApproximation PUnit.{1} s)]
    [hCharts : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    [hComp : CompactSpace (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s))
    (P_sch : Over S)
    [hInt : AlgebraicGeometry.IsIntegral P_sch.left]
    [hNoeth : IsLocallyNoetherian P_sch.left]
    [hProj : IsProjective P_sch.hom]
    [hFT : LocallyOfFiniteType P_sch.hom]
    [hPsmooth : SmoothOfRelativeDimension dP P_sch.hom]
    [hPt2 : T2Space (ComplexPoint P_sch)]
    [hPsc : SecondCountableTopology (ComplexPoint P_sch)]
    (hP : IsSeparatedDMFiniteType
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))))
    (E_P : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X)
    (hE_P_rank : ∀ (x : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_P.pullback x).rank t = 1)
    [iE_P : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E_P)]
    (L_P : InvertibleSheaf P_sch.left)
    (eP_iso : (E_P.pullback ⟨P_sch.left, ⟨⟨𝟙 P_sch.left⟩⟩⟩).obj ≅ L_P.obj)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))))
    (hev : IsProperMorphismDMStacks hM hP ev)
    [iN_M : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P))]
    (pTop : TopCat.of (ComplexPoint P_sch) ⟶ borelApproximation PUnit.{1} s)
    (hl :
      let lamB : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (borelApproximation PUnit.{1} s) 2 : Type) :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
      complexIntegralClass (TopCat.of (ComplexPoint P_sch)) 2
        (algebraicLineBundleFirstChernClass P_sch dP L_P) =
        (TopCat.singularCohomologyMap pTop 2).hom lamB)
    (insProd : DirectSum ℕ (fun l => ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (TopCat.of (ComplexPoint P_sch)) l)))
    (k : ℕ) (z : rationalChowGroup M.X ((k + 1 : ℕ) : ℤ)) :
    letI : P_sch.left.Over S := ⟨P_sch.hom⟩
    letI : LocallyOfFiniteType (P_sch.left ↘ S) := hFT
    let Xtop := TopCat.of (ComplexPoint P_sch)
    let cl := fun t : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup P_sch.left (t : ℤ)) →ₗ[ℚ]
          Homology ℚ Xtop (2 * t) from projectiveCycleClass P_sch (t : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ P_sch.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    let valAt := fun (t : ℕ) (u : rationalChowGroup M.X (t : ℤ)) =>
      cohomologyInvTotal (virtualBorelPushforward ℂ (2*s) (2*t) o pTop
        (qToCHomology Xtop (2*t) (cl t (chowProperPushforward ℂ (t : ℤ) hM hP ev hev u))) insProd)
    valAt k (rationalChowReindex (by push_cast; ring)
      (firstChernChowOperation M hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P))
        ((k + 1 : ℕ) : ℤ) z)) =
      borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ) * valAt (k+1) z := by
  intro Xtop cl valAt
  have hpp := (@firstChernChowOperation_pushforward_toEtale ℂ _ M _ hM hP ev
    hev E_P iE_P iN_M ((k+1 : ℕ) : ℤ) z).symm
  have hcl := @projectiveCycleClass_stack_firstChern P_sch hInt hNoeth hProj hFT dP k
    hPsmooth hPt2 hPsc hP E_P hE_P_rank iE_P L_P eP_iso
    (chowProperPushforward ℂ ((k+1 : ℕ) : ℤ) hM hP ev hev z)
  dsimp only [valAt]
  rw [chowProperPushforward_reindex, hpp]
  dsimp only at hcl hl
  erw [hcl, qToCHomology_rationalCapTwo, hl, virtualBorelPushforward_cap_degree_two]
  rw [← pow_one (borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)),
    ← cohomologyInvTotal_iter_cupL_eq_pow_mul, Function.iterate_one, LinearMap.comp_apply,
    cohomologyInvTotal_comp]

end HodgeAtoms

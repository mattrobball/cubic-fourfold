module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.group_projection_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_adjoint
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_evaluation.api
public noncomputable section
open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Evaluate a comparison between two derived pullbacks on the coinduced model. -/
theorem actionCoinductionAdjointOfAffine
    {X U : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom U X)
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U)
    (hf : IsRepresentableWith affineOverTest p)
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (hD : ∀ i, (D.X i).IsQuasicoherent)
    [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    {K : DerivedCategory (DifferentialStackModules X)}
    (e : DerivedCategory.Q.obj D ≅ K) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hX hG
    let ψ := inducedEtaleRingedToposMorphism a hX hG
    letI := (modulePullback_preserves_kflat_and_quasi_iso R T ψ).choose
    letI := (modulePullback_moduleDirectImage_additive p hX hG).2
    let A := modulePullback R T ψ
    let B := moduleDirectImage φ
    let C : CochainComplex (DifferentialStackModules U) ℤ := (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj D
    let J : CochainComplex (DifferentialStackModules X) ℤ := (B.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let ev := coinductionCochainEvaluation φ C
    let F := ringedToposTotalLeftPullback R T φ
    let G := ringedToposTotalLeftPullback R T ψ
    ∀ g : F.obj K ⟶ G.obj K,
    (∀ i, (J.X i).IsQuasicoherent) ∧ J.IsStrictlyGE (-1) ∧ J.IsStrictlyLE 0 ∧
    ∃ h : K ⟶ DerivedCategory.Q.obj J,
      F.map h ≫ ev = g ≫ G.map e.inv ≫ (ringedToposPullbackCochainComparison R T ψ).app D := by
  refine fun g => ?_
  have hh := actionCoinductionComparison p a hX hG hf D hD
  refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_⟩
  letI : (moduleDirectImage (inducedEtaleRingedToposMorphism p hX hG)).Additive :=
    (modulePullback_moduleDirectImage_additive p hX hG).2
  exact actionCoinductionAdjoint (inducedEtaleRingedToposMorphism p hX hG)
    (inducedEtaleRingedToposMorphism a hX hG) D e g hh.2.2.2

end HodgeAtoms

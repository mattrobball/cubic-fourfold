module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.ringed_map
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The specified complex and morphism realize the termwise coinduction adjoint. -/
def IsAffineCoinducedMap
    {X U : StackInGroupoids.{0}} (p a : StackInGroupoids.Hom U X)
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U)
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (K : DerivedCategory (DifferentialStackModules X))
    (e : DerivedCategory.Q.obj D ≅ K)
    (k : (@dmStackDerivedPullback X U p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K ⟶ (@dmStackDerivedPullback X U a hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K)
    (L : CochainComplex (DifferentialStackModules X) ℤ)
    (l : K ⟶ DerivedCategory.Q.obj L) : Prop :=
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
    L = J ∧ ∃ h : K ⟶ DerivedCategory.Q.obj J, HEq l h ∧
      F.map h ≫ ev = coinductionRingedToposMap p a hX hG K k ≫ G.map e.inv ≫
        (ringedToposPullbackCochainComparison R T ψ).app D

end HodgeAtoms

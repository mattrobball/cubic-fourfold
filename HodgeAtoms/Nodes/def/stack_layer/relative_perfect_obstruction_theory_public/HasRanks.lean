module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory




/-- The two vector bundles of a presented relative perfect obstruction theory have
the indicated constant ranks, as étale modules after transporting scalars along the
structure-sheaf comparison. -/
def RelativePerfectObstructionTheory.HasRanks
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY) (r₁ r₀ : ℕ) : Prop :=
  EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj (E.resolution.X (-1))) r₁ ∧
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj (E.resolution.X 0)) r₀


end HodgeAtoms.Stack

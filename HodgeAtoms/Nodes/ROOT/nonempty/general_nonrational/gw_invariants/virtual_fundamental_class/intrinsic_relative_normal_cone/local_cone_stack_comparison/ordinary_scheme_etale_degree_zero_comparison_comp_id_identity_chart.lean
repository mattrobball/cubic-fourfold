module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step (1) for `ordinary_scheme_etale_degree_zero_comparison_comp_id`: for a
scheme morphism `s : X ⟶ A`, the section-pair sheaf of the induced stack
morphism at the identity target chart has a section over the identity source
chart whose underlying algebraic-space morphism is `AlgSpace.ofScheme.map s`. -/
theorem ordinarySchemeEtaleDegreeZeroComparisonIdChartSquare {X A : Scheme.{u}} (s : X ⟶ A) :
    ∃ σ : ((sectionPairFunctor (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))).obj
      (((schemeEtaleComparisonFunctor A).obj (Scheme.Etale.mk (𝟙 A))).object)).obj.obj
        (op (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object)),
      σ.1 = AlgSpace.ofScheme.map s := by
  refine ⟨⟨AlgSpace.ofScheme.map s, ?_⟩, rfl⟩
  refine eqToIso ?_
  apply strongTrans_eq_of_pt (P := yoneda.obj A)
  intro T x
  rfl

end HodgeAtoms.Stack

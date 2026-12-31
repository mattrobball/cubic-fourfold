module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.RingTheory.Nagata
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A map between two modules placed in degree zero of the derived category is a map of
modules. -/
private def degreeZeroPreimage {X : StackInGroupoids.{u}} {M N : DifferentialStackModules X}
    (f : dmDegreeZero M ⟶ dmDegreeZero N) : M ⟶ N :=
  (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor
    (DifferentialStackModules X) 0)).preimage f

private theorem degreeZeroPreimage_spec {X : StackInGroupoids.{u}}
    {M N : DifferentialStackModules X} (f : dmDegreeZero M ⟶ dmDegreeZero N) :
    DerivedCategory.Q.map ((CochainComplex.singleFunctor (DifferentialStackModules X) 0).map
      (degreeZeroPreimage f)) = f :=
  (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor
    (DifferentialStackModules X) 0)).map_preimage f

/-- The morphism from the degree-zero bundle to relative differentials specified by the moving
resolution and the fixed obstruction morphism. -/
def descendedMovingDifferential {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    R.moving.bundles.complex.X 0 ⟶ (dmModulePullback
      (trivialActionUnderlyingMap D.inclusion.stack D.ambient D.inclusion.equivariant).left
      D.ambient.isDM.1 D.inclusion.isDM.1).obj
        (dmBaseDifferentials D.ambient.isDM.1 D.ambient.toStackOver.toBase) :=
  degreeZeroPreimage (R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentialsByUnderlying)

-- Without the seal Lean unfolds the derived category to match the two sides.
seal DerivedCategory.Q in
/-- The named chosen differential recovers the restriction of `φ` after inclusion of degree zero
into the derived category. -/
theorem descendedMovingDifferential_spec {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    DerivedCategory.Q.map
        ((CochainComplex.singleFunctor
          (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map
            (descendedMovingDifferential R)) =
      R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentialsByUnderlying :=
  degreeZeroPreimage_spec (X := (OnBase D.inclusion.stack).X) (M := R.moving.bundles.complex.X 0)
    (N := (dmModulePullback
      (trivialActionUnderlyingMap D.inclusion.stack D.ambient D.inclusion.equivariant).left
      D.ambient.isDM.1 D.inclusion.isDM.1).obj
        (dmBaseDifferentials D.ambient.isDM.1 D.ambient.toStackOver.toBase))
    (R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentialsByUnderlying)

end HodgeAtoms

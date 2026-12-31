module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.equivariant_surjection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.of_surjection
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

/-- The degree-zero bundle `N_0` of a moving resolution as a finite locally free module on
`[F/T']`, with the surjection `q` from its dual to the conormal sheaf of `[F/T'] ⟶ [X/T']` to which
the equivariant surjection `N_0^∨ ⟶ I/I²` descends: its composite with the conormal differential
is the restriction of `φ` on `H^0`, that is `N_0^∨ ⟶ H^0((Li^*E)_mov) ⟶ i^*Ω_{X/k}`. -/
@[blueprint "descended_moving_bundle"]
def DescendedMovingBundle {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) : Type _ :=
  DescendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient D.inclusion.equivariant
    (R.moving.bundles.complex.X 0) (R.moving.bundles.lin 0).lin
    (descendedMovingDifferential R)

/-- The defining equation for a descended moving bundle. -/
theorem DescendedMovingBundle_spec {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    DescendedMovingBundle R =
      DescendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient D.inclusion.equivariant
        (R.moving.bundles.complex.X 0) (R.moving.bundles.lin 0).lin
        (descendedMovingDifferential R) := by
  rfl

/-- The descended conormal surjection carried by a descended moving bundle. -/
def DescendedMovingBundle.conormal {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} {R : MovingBundleResolution D}
    (B : DescendedMovingBundle R) :
    let underlying : DescendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient
      D.inclusion.equivariant (R.moving.bundles.complex.X 0) (R.moving.bundles.lin 0).lin
      (descendedMovingDifferential R) := DescendedMovingBundle_spec R ▸ B
    StackConormalSurjection
      (stackActionQuotientMap
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.inclusion.stack D.ambient.stack
        (trivialCoherentAction _ D.inclusion.stack.val) D.ambient.action
        D.inclusion.equivariant).left underlying.bundle := by
  let underlying : DescendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient
    D.inclusion.equivariant (R.moving.bundles.complex.X 0) (R.moving.bundles.lin 0).lin
    (descendedMovingDifferential R) := DescendedMovingBundle_spec R ▸ B
  exact underlying.conormal

/-- The equivariant conormal surjection furnished by the fixed-cone theorem descends to the
quotient `[F/T']`. -/
@[blueprint "descended_moving_bundle_nonempty"]
theorem descendedMovingBundle_nonempty {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) : Nonempty (DescendedMovingBundle R) := by
  rw [DescendedMovingBundle_spec]
  exact nonempty_descendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient
    D.inclusion.equivariant D.inclusion.closed _ (R.moving.bundles.locallyFree 0)
    (R.moving.bundles.lin 0) _ (exists_equivariantConormalSurjection R)

/-- A descended moving bundle for `R`, chosen once here (sealed). The virtual pullback independence lemmas state how the result is independent of this choice. -/
def descendedMovingBundleChoice {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) : DescendedMovingBundle R :=
  (descendedMovingBundle_nonempty R).some

end HodgeAtoms

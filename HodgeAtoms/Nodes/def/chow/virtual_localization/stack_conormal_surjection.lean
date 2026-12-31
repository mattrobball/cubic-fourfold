module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.Topology.Sheaves.Flasque

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed base change of a morphism of stacks `f : F ⟶ X` along a scheme chart of `X`:
a morphism `t : T ⟶ X` from a scheme, an object `u` of `F` over a scheme `U`, and an arrow
from the image of `u` to the object classified by `t`, over a closed immersion `U ⟶ T`, which
is terminal among the objects of `F` over `t`. So `U` is the 2-fibre product `F ×_X T`. -/
structure ClosedBaseChangeChart {F X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F X) where
  T : Scheme.{u}
  t : StackInGroupoids.Hom (schemeStack T) X
  u : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor
  arrow : (Pseudofunctor.CoGrothendieck.map f).obj u ⟶ schemePointObject t
  closed : AlgebraicGeometry.IsClosedImmersion (show u.base ⟶ T from arrow.base)
  cartesian : Nonempty (IsTerminal (CostructuredArrow.mk arrow))

/-- The closed immersion `U ⟶ T` of a closed base change. -/
@[expose]
def ClosedBaseChangeChart.immersion {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    (A : ClosedBaseChangeChart f) : A.u.base ⟶ A.T :=
  A.arrow.base

instance ClosedBaseChangeChart.immersion_closed {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (A : ClosedBaseChangeChart f) :
    AlgebraicGeometry.IsClosedImmersion A.immersion :=
  A.closed

/-- A surjective linear map from the dual of a finite locally free module `N` on `F` to the
conormal sheaf of a closed immersion of stacks `f : F ⟶ X`, given on all smooth scheme charts
`T ⟶ X` as a surjective map from the dual of the restriction of `N` to the conormal sheaf of
the base change `U ⟶ T`, compatibly with base change between charts. -/
@[blueprint "stack_conormal_surjection"]
structure StackConormalSurjection {F X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F X)
    (N : StackFiniteLocallyFreeModule F) where
  /-- The map on a smooth chart. -/
  map : ∀ A : ClosedBaseChangeChart f, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
    ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj)
  /-- The map on a smooth chart is surjective. -/
  epi : ∀ (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
    Epi (map A hA)
  /-- The maps commute with base change along morphisms of charts. -/
  naturality : ∀ (A' A : ClosedBaseChangeChart f)
    (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
    (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = A'.arrow ≫ b)
    (sq : IsPullback A'.immersion a.base b.base A.immersion),
    (Scheme.Modules.pullback a.base).map (map A hA) ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
        (stackFiniteLocallyFree_trans N a)).hom ≫ map A' hA'

end HodgeAtoms.Stack

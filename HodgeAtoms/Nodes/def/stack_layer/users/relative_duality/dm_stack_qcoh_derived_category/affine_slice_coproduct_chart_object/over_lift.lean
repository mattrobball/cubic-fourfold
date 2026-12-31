module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- In the small étale site, a morphism of algebraic spaces `φ : W ⟶ V` lying over `U` (its
composite with the space map of `h : V ⟶ U` is the space map of `w : W ⟶ U`) lifts to a
morphism `W ⟶ V` of charts with space map `φ` whose composite with `h` is `w`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object_over_lift"]
theorem etaleSite_overLift {X : SchPseudofunctor.{u}}
    {U V W : AlgebraicSpaceEtaleObject X} (w : W ⟶ U) (h : V ⟶ U) (φ : W.V ⟶ V.V)
    (hφ : φ ≫ EtaleSiteHom.φ h = EtaleSiteHom.φ w) :
    ∃ ℓ : W ⟶ V, EtaleSiteHom.φ ℓ = φ ∧ ℓ ≫ h = w :=
  chart_overLift w h φ hφ

end HodgeAtoms.Stack

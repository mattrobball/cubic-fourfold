module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor




/-- Compose the component of `G.ihomComparison P` at `O`, the map on internal Homs
induced by `unitMap`, and precomposition by the inverse of `p`. -/
def dualityTargetTransport
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (G : C ⥤ D) [G.Monoidal] {P O : C} {P' O' : D}
    (p : G.obj P ≅ P') (unitMap : G.obj O ⟶ O') :
    G.obj ((ihom P).obj O) ⟶ (ihom P').obj O' :=
  (G.ihomComparison P).app O ≫ (ihom (G.obj P)).map unitMap ≫
    (MonoidalClosed.pre p.inv).app O'

/-- The internal-dual target transport along an isomorphism `p` and an isomorphism
`unitMap` is an isomorphism, provided the internal-Hom comparison component at `O`
is an isomorphism. -/
theorem dualityTargetTransport_isIso_of_isIso
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (G : C ⥤ D) [G.Monoidal] {P O : C} {P' O' : D}
    (p : G.obj P ≅ P') {unitMap : G.obj O ⟶ O'} [IsIso unitMap]
    [IsIso ((G.ihomComparison P).app O)] :
    IsIso (dualityTargetTransport G p unitMap) := by
  haveI : IsIso ((ihom (G.obj P)).map unitMap) := Functor.map_isIso _ _
  haveI : IsIso ((MonoidalClosed.pre p.inv).app O') := inferInstance
  exact inferInstanceAs (IsIso ((G.ihomComparison P).app O ≫
    (ihom (G.obj P)).map unitMap ≫ (MonoidalClosed.pre p.inv).app O'))




end HodgeAtoms

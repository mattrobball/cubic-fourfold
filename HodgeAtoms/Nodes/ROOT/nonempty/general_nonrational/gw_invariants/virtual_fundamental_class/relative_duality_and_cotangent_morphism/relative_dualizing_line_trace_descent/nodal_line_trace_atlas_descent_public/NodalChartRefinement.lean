module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.chart_public.isIsoRightAdjointSquareHcomp

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g








-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
















/-- A scheme refinement of two charts, with its compatibility over the original
relative stack morphism. The same data applies to scheme refinements of overlaps. -/
structure NodalChartRefinement
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U V : NodalSchemeChart f) where
  baseMap : V.base ⟶ U.base
  curveMap : V.curve ⟶ U.curve
  cartesian : IsPullback curveMap V.family U.family baseMap
  baseCell : Cell(schemeStack V.base,S;(schemeStackMap baseMap).vcomp U.toBase,V.toBase)
  curveCell : Cell(schemeStack V.curve,X;(schemeStackMap curveMap).vcomp U.toCurve,V.toCurve)
  coheres :
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell cartesian).hom
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫ cartesianSquareCell V.cartesian =
      (@asIso _ _ _ _ pasted
        (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
          (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell cartesian).hom)) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap V.family) baseCell


















end HodgeAtoms

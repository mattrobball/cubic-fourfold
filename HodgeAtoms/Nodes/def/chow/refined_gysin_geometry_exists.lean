module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_chart_comparisons
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.of_etale_charts.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Descending the scheme deformations gives the geometric diagram for refined Gysin. -/
@[blueprint "refined_gysin_geometry_exists"]
theorem refinedGysinGeometry_nonempty {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    Nonempty (RefinedGysinGeometry i g d (twoFibreProduct_dmFiniteType hY' hY hZ i g)) := by
  have hiC := ((isStackRegularClosedImmersionOfCodimension_iff d i.left).mp hi).1
  obtain ⟨N, hr, ⟨e⟩⟩ :=
    exists_baseNormalModule_of_isStackRegularClosedImmersionOfCodimension hY' hY i d hi
  obtain ⟨Q, hn⟩ := exists_closed_chart_conormal_comparisons hY'.1 hY.1 hiC N e
  exact refinedGysinGeometry_of_etaleNormalCharts hY' hY hZ i g d hi
    (twoFibreProduct_dmFiniteType hY' hY hZ i g) N hr
    (fun A ht => (Q A ht).hom) (fun A ht => (Q A ht).isIso_hom) hn

end HodgeAtoms.Stack

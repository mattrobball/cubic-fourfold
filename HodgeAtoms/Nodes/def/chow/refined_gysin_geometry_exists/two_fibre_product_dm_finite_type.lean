module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The separated finite-type Deligne–Mumford property is preserved by 2-fibre products. -/
theorem twoFibreProduct_dmFiniteType {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) :
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i) := by
  have h := product_separated_dm_stack g i hZ.2.2 hY.2.2 hY'.2.2 hZ.2.1 hY.2.1 hY'.2.1
    hZ.1 hY.1 hY'.1
  exact ⟨h.2, h.1,
    twoFibreProduct_finiteType g i hZ.1 hY.1 hY'.1 hZ.2.1 hY.2.1 hY'.2.1
      hZ.2.2 hY.2.2 hY'.2.2⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The small étale site of the Deligne–Mumford slice extension of `F` has binary
products and pullbacks. Step of `big_flat_small_etale_geometric_morphism`. -/
@[blueprint "big_flat_small_etale_site_limits"]
theorem bigFlatSmallEtaleSiteLimits
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    HasBinaryProducts (AlgebraicSpaceEtaleObject X) ∧
      HasPullbacks (AlgebraicSpaceEtaleObject X) := by
  exact ⟨etaleSite_hasBinaryProducts (StackOver.ofSlice F hF hStk).X _hDM, etaleSite_hasPullbacks (sliceExtension F)⟩

end HodgeAtoms.Stack

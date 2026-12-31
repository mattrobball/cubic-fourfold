module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On a piece of the partition, the 2-fibre product along the piece inclusion and the
stabilization is separated Deligne–Mumford of finite type, its second projection is proper,
and its first projection is flat of pure relative dimension one. -/
@[blueprint "two_fibre_product_piece_properties"]
theorem twoFibreProduct_piece_properties {K : Type u} [Field K]
    {M M' P : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (hP : IsSeparatedDMFiniteType P)
    (j : StackOver.Hom P M) (g : StackOver.Hom M' M)
    (hj : IsProperMorphismDMStacks hP hM j)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgPure : IsPureRelativeDimensionDMStacks g.left 1) :
    ∃ hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct j g),
      IsProperMorphismDMStacks hQ hM' (StackOver.twoFibreProductSnd j g) ∧
      IsFlatMorphismDMStacks (StackOver.twoFibreProductFst j g).left ∧
      IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst j g).left 1 := by
  have hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct j g) :=
    twoFibreProduct_dmFiniteType hM' hM hP g j
  exact ⟨hQ, twoFibreProductSnd_isProper_of_isTwoCartesian hM hM' hP g j hQ hj,
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hM hM' hP g j hgFlat 1 hgPure⟩

end HodgeAtoms.Stack

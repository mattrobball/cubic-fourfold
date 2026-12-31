module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square over a flat pure-dimension projection and a flat
pure-dimension base change, the two projections of the square are flat of the same
pure relative dimensions as the maps they base-change. -/
@[blueprint "dm_cartesian_flat_pure_transfer"]
theorem dmCartesianFlatPureTransfer
    {K : Type u} [Field K]
    {X X' : StackOver (Spec (CommRingCat.of K))} {r s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (g : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hV : IsSeparatedDMFiniteType ⟨V.total, V.proj.vcomp X.toBase⟩)
    (hFlatV : IsFlatMorphismDMStacks V.proj)
    (hDimV : IsPureRelativeDimensionDMStacks V.proj r)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
      (stackFiniteLocallyFree_pullback g.left M))
    (hW : IsSeparatedDMFiniteType
      (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (gV : StackOver.Hom
      (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (sqV : TwoCartesianSquare V.proj g.left)
    (hapex : sqV.apex = W.total.toSchPseudofunctor)
    (hfst : HEq sqV.fst gV.left) (hsnd : HEq sqV.snd W.proj) :
    IsFlatMorphismDMStacks W.proj ∧ IsPureRelativeDimensionDMStacks W.proj r ∧
      IsFlatMorphismDMStacks gV.left ∧ IsPureRelativeDimensionDMStacks gV.left s := by
  -- The projections of `V` and `W` as morphisms over `Spec K`.
  let pV : StackOver.Hom
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X :=
    StackOver.Hom.mk' V.proj (by intro T x; rfl)
  let pW : StackOver.Hom
      (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X' :=
    StackOver.Hom.mk' W.proj (by intro T x; rfl)
  -- Destruct the square and substitute the apex and projection identifications.
  obtain ⟨hgF, hgG, hgH, apex, fst', snd', comm, isEq⟩ := sqV
  subst hapex
  cases eq_of_heq hfst
  cases eq_of_heq hsnd
  -- Second projection: base change of `V.proj` along `g`.
  have hSnd : IsFlatMorphismDMStacks W.proj ∧ IsPureRelativeDimensionDMStacks W.proj r :=
    twoCartesianSquare_snd_flat_pure ⟨hgF, hgG, hgH, _, _, _, comm, isEq⟩ hFlatV hDimV
  -- The square as a 2-Cartesian square of stacks over `K`.
  have hsq : IsTwoCartesian gV.left pW.left pV.left g.left :=
    ⟨⟨hgF, hgG, hgH, _, _, _, comm, isEq⟩, rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨e, heEquiv, ⟨isoSnd⟩, ⟨isoFst⟩⟩ :=
    isTwoCartesian_equiv_twoFibreProduct g pV pW gV hsq
  -- The canonical 2-fibre product is separated DM of finite type.
  have hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct pV g) :=
    twoFibreProduct_dmFiniteType hX' hX hV g pV
  -- First projection of the canonical product: base change of `g` along `V.proj`.
  have hFst := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    hX hX' hV g pV flat s pure
  -- The comparison equivalence is flat of pure relative dimension `0`.
  have hE := equiv_isProper_flat_pureDimensionZero hW hQ e heEquiv
  -- Hence so is its composite with the first projection, of pure dimension `s`.
  have hComp := flat_and_pure_rel_dim_comp hW hQ hV e (StackOver.twoFibreProductFst pV g)
    hE.2.1 hFst.1 0 s hE.2.2 hFst.2
  have hCompDim : IsPureRelativeDimensionDMStacks
      (e.left ≫ (StackOver.twoFibreProductFst pV g).left) s := by
    simpa using hComp.2
  refine ⟨hSnd.1, hSnd.2, ?_, ?_⟩
  · exact dmStacks_iso_transfer_flat isoFst hComp.1
  · exact dmStacks_iso_transfer_pure isoFst hCompDim

end HodgeAtoms.Stack

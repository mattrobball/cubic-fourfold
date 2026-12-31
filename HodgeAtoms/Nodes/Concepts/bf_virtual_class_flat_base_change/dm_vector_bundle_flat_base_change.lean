module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_pullback_algebra
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_pullback_cartesian
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_cartesian_flat_pure_transfer
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_stack

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat base change of a rank-`r` algebraic vector bundle total space on a separated
finite-type Deligne–Mumford stack yields a rank-`r` vector bundle total space for the
pulled-back module together with a 2-Cartesian flat morphism of the same relative dimension. -/
@[blueprint "dm_vector_bundle_flat_base_change"]
theorem dmVectorBundleFlatBaseChange
    {K : Type u} [Field K]
    {X X' : StackOver (Spec (CommRingCat.of K))} {r s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (g : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hV : IsSeparatedDMFiniteType ⟨V.total, V.proj.vcomp X.toBase⟩)
    (hFlatV : IsFlatMorphismDMStacks V.proj)
    (hDimV : IsPureRelativeDimensionDMStacks V.proj r) :
    ∃ (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
        (stackFiniteLocallyFree_pullback g.left M)),
      let VOver : StackOver (Spec (CommRingCat.of K)) := ⟨V.total, V.proj.vcomp X.toBase⟩
      let WOver : StackOver (Spec (CommRingCat.of K)) := ⟨W.total, W.proj.vcomp X'.toBase⟩
      ∃ (_hW : IsSeparatedDMFiniteType WOver)
        (_hFlatW : IsFlatMorphismDMStacks W.proj)
        (_hDimW : IsPureRelativeDimensionDMStacks W.proj r)
        (gV : StackOver.Hom WOver VOver)
        (_hgVFlat : IsFlatMorphismDMStacks gV.left)
        (_hgVPure : IsPureRelativeDimensionDMStacks gV.left s)
        (eV : (gV.left ≫ V.proj : W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
          W.proj ≫ g.left)
        (sqV : TwoCartesianSquare V.proj g.left),
        sqV.apex = W.total.toSchPseudofunctor ∧
          HEq sqV.fst gV.left ∧ HEq sqV.snd W.proj ∧ HEq sqV.comm eV := by
  obtain ⟨G⟩ := bundleGeometry_totalStackExists X'.X hX'.1 r
    (stackFiniteLocallyFree_pullback g.left M) (by
      intro x t
      exact (congrArg
        (fun L : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf x.base => L.rank t)
        (stackFiniteLocallyFree_pullback_pullback g.left M x)).trans
          (V.rank_eq ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
  obtain ⟨W, _hWG⟩ := dmVectorBundlePullbackAlgebra hX hX' g M V G
  obtain ⟨gV, eV, sqV, hapex, hfst, hsnd, hcomm⟩ :=
    dmVectorBundlePullbackCartesian hX hX' g M V W
  have hW : IsSeparatedDMFiniteType
      (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase X' hX' r _ W
  obtain ⟨hFlatW, hDimW, hgVFlat, hgVPure⟩ :=
    dmCartesianFlatPureTransfer hX hX' g flat pure M V hV hFlatV hDimV W hW gV sqV
      hapex hfst hsnd
  exact ⟨W, hW, hFlatW, hDimW, gV, hgVFlat, hgVPure, eV, sqV, hapex, hfst, hsnd, hcomm⟩

end HodgeAtoms.Stack

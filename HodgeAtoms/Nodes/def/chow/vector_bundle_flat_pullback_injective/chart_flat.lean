module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The open embedding `j : V → P` of the total space of a vector bundle into its projective
completion `P = P_X(E ⊕ 𝒪_X)` (the graph map onto the standard affine chart followed by the
chart inclusion) is flat of pure relative dimension zero. -/
@[blueprint "projective_completion_chart_flat"]
theorem projectiveCompletionChart_flat {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    let V := bundleTotalSpace (W := X) hX bundle
    let j : StackOver.Hom V (projectiveCompletionProjPair X hX E bundle.rank_eq).1 :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E bundle.rank_eq))
        (Z := StackOver.toOver (projectiveCompletionProjPair X hX E bundle.rank_eq).1)
        (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX E bundle.rank_eq)
    IsFlatMorphismDMStacks j.left ∧ IsPureRelativeDimensionDMStacks j.left 0 := by
  have hgraph : (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle).left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle).left).2
      (projectiveCompletionGraphMap_isEquiv X hX E bundle.rank_eq bundle)
  have hincl := projectiveCompletionAffineChartIncl_isOpen X hX E bundle.rank_eq
  have hj := representableOpenImmersion_vcomp_of_isFiberwiseEquiv
    (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle).left hgraph
    (projectiveCompletionAffineChartIncl X hX E bundle.rank_eq).left hincl
  exact representableOpenImmersion_flat_pure_zero _ hj

end HodgeAtoms.Stack

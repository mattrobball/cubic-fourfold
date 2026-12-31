module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties_public.integralClosedSubstack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.etale_atlas_invariants

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a normal integral scheme `Z` over `Spec K`, viewed as its associated stack `X_Z`, a whole
integral closed substack `ZW` of dimension `m + 1` forces `Z` itself to have topological Krull
dimension `m + 1`. -/
@[blueprint "normal_scheme_stack_whole_substack_topological_krull_dim"]
theorem normalSchemeStack_wholeSubstack_topologicalKrullDim
    {K : Type u} [Field K]
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom]
    (m : ℤ)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZW_top : ZW.W.objects.prop = ⊤)
    (hZW_dim : ZW.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) :
    topologicalKrullDim Z.left =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ := by
  obtain ⟨U, t, ht, hts⟩ := ZW.etaleAtlas_exists
  have hdimU : topologicalKrullDim U = ZW.dimension := ZW.dimension_eq_atlas U t ht hts
  let p : StackInGroupoids.Hom (schemeStack U)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X :=
    t.vcomp (ClosedSubstack.inclusionOver _ ZW.W).left
  have hrepE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    (IntegralSubstack.closedSubstackTop_repIff ZW.W.isClosedUnderMapObj hZW_top rfl
      (HoldsViaSome @Etale)).2 ht
  have hrepS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    (IntegralSubstack.closedSubstackTop_repIff ZW.W.isClosedUnderMapObj hZW_top rfl
      (HoldsViaSome @Surjective)).2 hts
  have hdim := (schemeWholeSubstack_etaleAtlasInvariants U p hrepE hrepS).2
  rw [← hZW_dim, ← hdimU, hdim]

end HodgeAtoms.Stack

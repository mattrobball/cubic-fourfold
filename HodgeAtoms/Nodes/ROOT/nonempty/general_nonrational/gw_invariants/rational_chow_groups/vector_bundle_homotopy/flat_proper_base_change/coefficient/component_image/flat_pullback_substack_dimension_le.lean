module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_component_chart_exists
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_atlas_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The dimension of an integral closed substack in a flat inverse image is bounded by the
dimension of the base substack plus the relative dimension. -/
@[blueprint "HodgeAtoms.Stack.flatPullbackSubstackDimensionLe"]
theorem flatPullbackSubstackDimensionLe
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X)
    (hZ : IsContainedInInverseImage f.left V.W Z.W) :
    Z.dimension ≤ WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := by
  classical
  obtain ⟨T, t, hTnoeth, htE, htS, hTdim, U, p, hUnoeth, hpE, hpS, hPure⟩ :=
    flat_pullback_component_chart_exists K hX hY f n hn V
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    t.vcomp (V.W.inclusionOver Y).left
  let g : U ⟶ T :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  haveI : IsLocallyNoetherian T := hTnoeth
  haveI : IsLocallyNoetherian U := hUnoeth
  haveI : PureRelativeDimension n g := hPure
  have hUdim : topologicalKrullDim U ≤ topologicalKrullDim T + (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE g
  have hnat : Int.toNat (k + (n : ℤ)) = Int.toNat k + n := by omega
  obtain ⟨q, hqE, hqS⟩ := flatPullbackAtlasComp f V t htE htS p hpE hpS
  obtain ⟨B_Z, i, hi, hBred, qZ, hqZE, hqZS, hqEq, _hpullback, hgeneric⟩ :=
    closed_substack_etale_pullback f V Z hZ U q hqE hqS
  have hBdim : topologicalKrullDim B_Z ≤ topologicalKrullDim U := by
    have hEmb : Topology.IsClosedEmbedding i.base := by
      letI : AlgebraicGeometry.IsClosedImmersion i := hi
      exact AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i
    exact hEmb.isEmbedding.isInducing.topologicalKrullDim_le
  calc
    Z.dimension = topologicalKrullDim B_Z :=
      (Z.dimension_eq_atlas B_Z qZ hqZE hqZS).symm
    _ ≤ topologicalKrullDim U := hBdim
    _ ≤ topologicalKrullDim T + (n : WithBot ℕ∞) := hUdim
    _ = V.dimension + (n : WithBot ℕ∞) := by rw [hTdim]
    _ = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := by
      rw [hV, hnat]
      simp

end HodgeAtoms.Stack

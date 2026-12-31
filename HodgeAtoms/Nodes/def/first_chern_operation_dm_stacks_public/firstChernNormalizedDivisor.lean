module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u






/-- Given an invertible sheaf `F` on an integral closed substack `W` of `Y`, a nonzero rational
section `s` of `F`, and a normalization `a : W̃ ⟶ W`, form the degree-`d` section divisor cycle
`div(a.nu^* s)` on `a.source`, using the unique continuous induced map on point spaces from
`points_map_continuous_existsUnique`. -/
def firstChernNormalizedDivisor
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a : normalizationDatum Y W) (d : ℤ) :
    rationalCycleGroupDMStack a.source a.sourceWhole.isDeligneMumford
      a.sourceWhole.isSeparated a.sourceWhole.isFiniteType d :=
  have hPts := points_map_continuous_existsUnique
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
  let fPts := hPts.choose
  have hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts :=
    hPts.choose_spec.1.1
  have hfPtsEq := hPts.choose_spec.1.2
  have hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A) :=
    fun A hOpen hDense =>
      normalization_points_dense_preimage Y W a fPts hfPts hfPtsEq A hOpen hDense
  have hMInv := isInvertible_rationalSectionPullbackTarget
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
    a.sourceWhole.isDeligneMumford hWDM F hFInv
  have hsPull := private_decl% (normalization_rationalSectionPullback_ne_zero Y W a hWDM F
    fPts hfPts hfPtsEq hPullDense s hs)
  @sectionDivisor _ _ _ _ Y W a _ hMInv _ hsPull d



end HodgeAtoms.Stack

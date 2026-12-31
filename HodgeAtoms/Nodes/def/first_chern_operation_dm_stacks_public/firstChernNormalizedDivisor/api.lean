module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The normalized divisor is the section divisor of the pullback along the normalization. -/
theorem firstChernNormalizedDivisor_eq_sectionDivisor
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a : normalizationDatum Y W) (d : ℤ) :
    let hPts := points_map_continuous_existsUnique
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
    let fPts := hPts.choose
    let hfPts := hPts.choose_spec.1.1
    let hfPtsEq := hPts.choose_spec.1.2
    let hPullDense := fun A hOpen hDense =>
      normalization_points_dense_preimage Y W a fPts hfPts hfPtsEq A hOpen hDense
    let hMInv := isInvertible_rationalSectionPullbackTarget
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM F hFInv
    let hsPull := normalization_rationalSectionPullback_ne_zero Y W a hWDM F
      fPts hfPts hfPtsEq hPullDense s hs
    firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d =
      @sectionDivisor _ _ _ _ Y W a _ hMInv _ hsPull d := by
  rfl

/-- `firstChernNormalizedDivisor` is the section divisor of the pullback of the section along any
morphism `φ` equal to the normalization morphism, computed with any point-space map satisfying the
compatibility conditions. -/
theorem firstChernNormalizedDivisor_eq_sectionDivisor_of_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a : normalizationDatum Y W) (d : ℤ)
    (φ : StackInGroupoids.Hom a.source.X W.W.toStack)
    (hφ : φ = a.nu.left)
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (hMInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM F))
    (hsPull : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM F
      fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection a.source.X
        (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM F)) :
    firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d =
      @sectionDivisor _ _ _ _ Y W a _ hMInv _ hsPull d := by
  subst φ
  have hPts := points_map_continuous_existsUnique
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
  have hfPts_eq : fPts = hPts.choose :=
    hPts.unique ⟨hfPts, hfPtsEq⟩ hPts.choose_spec.1
  subst fPts
  unfold firstChernNormalizedDivisor
  rfl

end HodgeAtoms.Stack

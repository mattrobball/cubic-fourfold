module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The order along `D` of the pullback of a transported pure tensor power is the exponent
times the order of the pullback of the original section: pullbacks commute with transport
and with pure tensor powers up to isomorphisms, orders are invariant under transport along
isomorphisms, and orders multiply under pure tensor powers. -/
@[blueprint "section_order_pullback_tensor_power"]
theorem sectionOrder_pullback_tensorPowerRationalSection_mapIso
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F G : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      W.W.toStack.toSchPseudofunctor) F]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      W.W.toStack.toSchPseudofunctor) G]
    (k : ℕ) (hk : 1 ≤ k)
    (ψ : ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison W.W.toStack).hom).obj F) k).1) ≅ G)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (φ : StackInGroupoids.Hom a.source.X W.W.toStack)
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
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford
        hWDM F)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford
        hWDM G)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      W.W.toStack.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison W.W.toStack).hom).obj F) k).1)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford
        hWDM
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison W.W.toStack).hom).obj F) k).1))]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison a.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing a.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison a.source.X).hom).obj
            (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford
              hWDM F)) k).1)]
    (ht1 : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM G
      fPts hfPts hfPtsEq hPullDense
      (rationalSectionMapIso ψ (tensorPowerRationalSection F k s)) ≠
      zeroRationalSection a.source.X _)
    (ht2 : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM F
      fPts hfPts hfPtsEq hPullDense s ≠ zeroRationalSection a.source.X _)
    (D : IntegralClosedSubstack a.source) :
    sectionOrder Y W a _
      (rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM G
        fPts hfPts hfPtsEq hPullDense
        (rationalSectionMapIso ψ (tensorPowerRationalSection F k s)))
      ht1 D =
      (k : ℤ) * sectionOrder Y W a _
        (rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM F
          fPts hfPts hfPtsEq hPullDense s) ht2 D := by
  obtain ⟨ι₂, hι₂⟩ := rationalSectionPullback_tensorPowerRationalSection φ
    a.sourceWhole.isDeligneMumford hWDM F k fPts hfPts hfPtsEq hPullDense s
  have htTensorPull := tensorPowerRationalSection_ne_zero
    a.sourceWhole a.source_is_whole _ inferInstance k hk _ ht2
  have htPullT0 : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM _
      fPts hfPts hfPtsEq hPullDense (tensorPowerRationalSection F k s) ≠
      zeroRationalSection a.source.X _ := by
    rw [hι₂]
    exact rationalSectionMapIso_ne_zero ι₂ _ htTensorPull
  obtain ⟨ι₁, hι₁⟩ := rationalSectionPullback_rationalSectionMapIso φ
    a.sourceWhole.isDeligneMumford hWDM ψ fPts hfPts hfPtsEq hPullDense
    (tensorPowerRationalSection F k s)
  have ordCongr : ∀ {M : SheafOfModules.{u + 1}
        (structureSheaf a.source.X.toSchPseudofunctor)}
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
        a.source.X.toSchPseudofunctor) M]
      {u v : rationalSection a.source.X M}, u = v →
      ∀ (hu : u ≠ zeroRationalSection a.source.X M)
        (hv : v ≠ zeroRationalSection a.source.X M)
        (D : IntegralClosedSubstack a.source),
        sectionOrder Y W a M u hu D = sectionOrder Y W a M v hv D := by
    intro M _ u v h hu hv D
    subst h
    rfl
  exact (ordCongr hι₁ ht1 (rationalSectionMapIso_ne_zero ι₁ _ htPullT0) D).trans
    ((sectionOrder_rationalSectionMapIso Y W a _ _ ι₁ _ htPullT0 D).trans
    ((ordCongr hι₂ htPullT0 (rationalSectionMapIso_ne_zero ι₂ _ htTensorPull) D).trans
    ((sectionOrder_rationalSectionMapIso Y W a _ _ ι₂ _ htTensorPull D).trans
      (sectionOrder_tensorPowerRationalSection Y W a _ _ ht2 k hk htTensorPull D))))

end HodgeAtoms.Stack

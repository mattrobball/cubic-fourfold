module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import Mathlib.Analysis.RCLike.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_pullback_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

private theorem firstChernNormalizedDivisor_tensorPower_ord_aux
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (LN LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hLNInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN)
    (hLMInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LM)
    (k : ℕ) (hk : 1 ≤ k)
    (ψ : ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison W.W.toStack).hom).obj LN) k).1) ≅ LM)
    (s : rationalSection W.W.toStack LN) (hs : s ≠ zeroRationalSection W.W.toStack LN)
    (t : rationalSection W.W.toStack LM)
    (ht_eq : t = rationalSectionMapIso ψ (tensorPowerRationalSection LN k s))
    (φ : StackInGroupoids.Hom a.source.X W.W.toStack)
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t' : StackInGroupoids.Hom (schemeStack T) a.source.X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t' x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t' φ) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (hLNpullInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM LN))
    (hLMpullInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM LM))
    (htPull : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM LM
      fPts hfPts hfPtsEq hPullDense t ≠ zeroRationalSection a.source.X _)
    (hsPull : rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM LN
      fPts hfPts hfPtsEq hPullDense s ≠ zeroRationalSection a.source.X _)
    (D : IntegralClosedSubstack a.source) :
    @sectionOrder _ _ _ _ Y W a _ hLMpullInv _ htPull D =
      (k : ℤ) * @sectionOrder _ _ _ _ Y W a _ hLNpullInv _ hsPull D := by
  subst t
  have hLNhInv := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison W.W.toStack).hom LN (hM := hLNInv)
  have hTInv := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison W.W.toStack).inv
    (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).hom).obj LN) k).1
    (hM := isInvertible_nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).hom).obj LN) k hk (hE := hLNhInv))
  have hTpullInv := isInvertible_rationalSectionPullbackTarget
    φ a.sourceWhole.isDeligneMumford hWDM _ hTInv
  have hLNpullhInv := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison a.source.X).hom
    (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM LN)
    (hM := hLNpullInv)
  have hTpullFromPullInv := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison a.source.X).inv
    (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing a.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison a.source.X).hom).obj
        (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM LN)) k).1
    (hM := isInvertible_nFoldSheafTensorPower
      (structureSheafCommRing a.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison a.source.X).hom).obj
        (rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hWDM LN)) k hk
      (hE := hLNpullhInv))
  exact @sectionOrder_pullback_tensorPowerRationalSection_mapIso _ _ _ _ Y W a hWDM LN LM
    hLNInv hLMInv k hk ψ s hs φ fPts hfPts hfPtsEq hPullDense
    hLNpullInv hLMpullInv hTInv hTpullInv hTpullFromPullInv htPull hsPull D

@[blueprint "HodgeAtoms.Stack.normalization_rationalSectionPullback_ne_zero_of_eq"]
theorem normalization_rationalSectionPullback_ne_zero_of_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (M : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (φ : StackInGroupoids.Hom a.source.X W.W.toStack)
    (hφ : φ = a.nu.left)
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t' : StackInGroupoids.Hom (schemeStack T) a.source.X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t' x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t' φ) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (s : rationalSection W.W.toStack M)
    (hs : s ≠ zeroRationalSection W.W.toStack M) :
    rationalSectionPullback φ a.sourceWhole.isDeligneMumford hWDM M
      fPts hfPts hfPtsEq hPullDense s ≠ zeroRationalSection a.source.X _ := by
  subst φ
  exact normalization_rationalSectionPullback_ne_zero Y W a hWDM M
    fPts hfPts hfPtsEq hPullDense s hs

private theorem firstChernNormalizedDivisor_tensorPower_gen_aux
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (LN LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hLNInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN)
    (hLMInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LM)
    (k : ℕ) (hk : 1 ≤ k)
    (ψ : ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison W.W.toStack).hom).obj LN) k).1) ≅ LM)
    (s : rationalSection W.W.toStack LN) (hs : s ≠ zeroRationalSection W.W.toStack LN)
    (t : rationalSection W.W.toStack LM) (ht' : t ≠ zeroRationalSection W.W.toStack LM)
    (ht_eq : t = rationalSectionMapIso ψ (tensorPowerRationalSection LN k s))
    (d : ℤ)
    (φ : StackInGroupoids.Hom a.source.X W.W.toStack)
    (hφ : φ = a.nu.left) :
    firstChernNormalizedDivisor Y W hWDM LM hLMInv t ht' a d =
      (k : ℚ) • firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a d := by
  obtain ⟨fPts, ⟨hfPts, hfPtsEq⟩, _⟩ := points_map_continuous_existsUnique φ
  have hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A) := by
    intro A hAopen hAdense
    exact normalization_points_dense_preimage Y W a fPts hfPts (hφ ▸ hfPtsEq) A hAopen hAdense
  have hLNpullInv := isInvertible_rationalSectionPullbackTarget
    φ a.sourceWhole.isDeligneMumford hWDM LN hLNInv
  have hLMpullInv := isInvertible_rationalSectionPullbackTarget
    φ a.sourceWhole.isDeligneMumford hWDM LM hLMInv
  have hsPull := normalization_rationalSectionPullback_ne_zero_of_eq Y W a hWDM LN
    φ hφ fPts hfPts hfPtsEq hPullDense s hs
  have htPull := normalization_rationalSectionPullback_ne_zero_of_eq Y W a hWDM LM
    φ hφ fPts hfPts hfPtsEq hPullDense t ht'
  rw [firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y W hWDM LM hLMInv t ht' a d
        φ hφ fPts hfPts hfPtsEq hPullDense hLMpullInv htPull,
      firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y W hWDM LN hLNInv s hs a d
        φ hφ fPts hfPts hfPtsEq hPullDense hLNpullInv hsPull]
  exact @sectionDivisor_smul_of_orders _ _ _ _ Y W a _ _ hLNpullInv hLMpullInv
    _ hsPull _ htPull d k fun D =>
      firstChernNormalizedDivisor_tensorPower_ord_aux Y W a hWDM LN LM hLNInv hLMInv k hk
        ψ s hs t ht_eq φ fPts hfPts hfPtsEq hPullDense hLNpullInv hLMpullInv htPull hsPull D

/-- The normalized section divisor of the transport of a pure tensor power: if `ψ` is the
isomorphism from the transported `k`-fold tensor power of the transported `N`-fold tensor
power of `E` to the transported `M`-fold tensor power (`M = N * k`), then the
degree-`d` normalized divisor of the transport of the pure `k`-th tensor power of `s` is
`k` times that of `s`. -/
@[blueprint "normalized_divisor_tensor_power_smul"]
theorem firstChernNormalizedDivisor_tensorPower_smul
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (a : normalizationDatum Y W)
    (E : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)))
    (hEInv : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) E)
    (N k M : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : M = N * k)
    (s : rationalSection W.W.toStack
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1))
    (hs : s ≠ zeroRationalSection W.W.toStack _)
    (d : ℤ) :
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1
    let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LN_pow
    have hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv LN_pow
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N hN (hE := hEInv))
    let LM_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E M).1
    let LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LM_pow
    have hLMInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) LM :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv LM_pow
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E M
          (by rw [hM]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
          (hE := hEInv))
    ∀ (ψ : ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison W.W.toStack).hom).obj LN) k).1) ≅ LM)
      (ht : rationalSectionMapIso ψ (tensorPowerRationalSection LN k s) ≠
        zeroRationalSection W.W.toStack LM),
      firstChernNormalizedDivisor Y W hWDM LM hLMInv
          (rationalSectionMapIso ψ (tensorPowerRationalSection LN k s)) ht a d =
        (k : ℚ) • firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a d := by
  intro LN_pow LN hLNInv LM_pow LM hLMInv ψ ht
  exact firstChernNormalizedDivisor_tensorPower_gen_aux Y W a hWDM LN LM hLNInv hLMInv k hk
    ψ s hs (rationalSectionMapIso ψ (tensorPowerRationalSection LN k s)) ht rfl d
    a.nu.left rfl

end HodgeAtoms.Stack

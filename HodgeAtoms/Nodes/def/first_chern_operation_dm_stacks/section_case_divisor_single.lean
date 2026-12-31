module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_generic_factor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api

import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If just one component can map into the zero substack and its local zero scheme
is a reduced closed point at the generic stalk, the normalized divisor is its unit cycle. -/
theorem section_case_divisor_single
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X)
    (a : normalizationDatum X V)
    (k : ℤ) (hk : 0 ≤ k) (D₀ : IntegralClosedSubstack a.source)
    (hd : D₀.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (huniq : ∀ D : IntegralClosedSubstack a.source,
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      (∀ (T : Scheme.{u}) (x : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
        (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).objects.prop ⟨op T⟩
          ((((D.W.inclusionOver a.source).left.vcomp
            (a.nu.left.vcomp (V.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
      D = D₀) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
    have hLInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
    let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX hVDM L
    let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
    have hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
        (hM := @isInvertible_restrictLineBundleToSubstack _ X hX L hLInv V)
    let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX F s V)
    let fPts := (points_map_continuous_existsUnique a.nu.left).choose
    let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
    let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
    let hPullDense := fun A hOpen hDense =>
      normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
    let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
    let sPull := rationalSectionPullback a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      fPts hfPts hfPtsEq hPullDense (rationalSectionOfHom LN σLN)
    have _hMq : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) Mq :=
      isInvertible_rationalSectionPullbackTarget a.nu.left
      a.sourceWhole.isDeligneMumford hVDM LN hLNInv
    ∀ (hs : rationalSectionOfHom LN σLN ≠ zeroRationalSection V.W.toStack LN)
      (c : sectionOrderChartEtale X V a D₀)
    (r : rationalSectionRepresentative a.source.X Mq)
    (_hr : rationalSection.mk r = sPull) (htop : r.denseOpen.val = Set.univ)
    (Lc : InvertibleSheaf c.U)
    (e : uliftModulePresheaf.{u + 1} _ Lc.obj.val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj Mq).val)
    (σ : Γ(Lc.obj, ⊤)) (_hσ : σ ≠ 0)
    (_he : e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
      (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
        fun _ _ _ => by rw [htop]; trivial⟩))
    (_hm : (Lc.zeroIdealSheaf σ).stalkIdeal c.u =
      IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u)),
      firstChernNormalizedDivisor X V hVDM LN hLNInv (rationalSectionOfHom LN σLN) hs a k =
        Finsupp.single ⟨D₀, hd, hk⟩ 1 := by
  classical
  intro hV hVDM L hLInv LV LN hLNInv σLN fPts hfPts hfPtsEq hPullDense Mq sPull hMq
    hs c r hr htop Lc e σ hσ heq hmax
  have hp : sPull ≠ zeroRationalSection a.source.X Mq :=
    normalization_rationalSectionPullback_ne_zero X V a hVDM LN fPts hfPts hfPtsEq hPullDense _ hs
  apply Finsupp.ext
  intro i
  refine (coeff_firstChernNormalizedDivisor X V hVDM LN hLNInv _ hs a k i).trans ?_
  change (sectionOrder X V a Mq sPull hp i.val : ℚ) = _
  by_cases hi : i = ⟨D₀, hd, hk⟩
  · subst i
    erw [Finsupp.single_eq_same,
      sectionOrder_eq_one_of_global_representative X V a Mq sPull hp D₀ c r hr htop Lc e σ hσ heq hmax,
      Int.cast_one]
  · rw [Finsupp.single_eq_of_ne hi]
    have hz := section_case_global_section_order_zero_of_notMem_zeroSubstack X hX F s V a i.val hp
    have hzero : sectionOrder X V a Mq sPull hp i.val = 0 := by
      apply hz
      intro T t' x hx hmem
      apply hi
      apply Subtype.ext
      apply huniq i.val i.property.1
      let f : StackInGroupoids.Hom i.val.W.toStack X.X := (i.val.W.inclusionOver a.source).left.vcomp
        (a.nu.left.vcomp (V.W.inclusionOver X).left)
      let η := dmFiniteTypeProperStacks.pointOfScheme i.val.W.toStack T t' x
      have he : stackPointsMap f η =
          V.W.pointsMap (fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (t'.vcomp (i.val.W.inclusionOver a.source).left) x)) := by
        let t₀ := t'.vcomp (i.val.W.inclusionOver a.source).left
        let t₁ := t₀.vcomp a.nu.left
        refine (stackPointsMap_pointOfScheme t' f x).trans ?_
        refine (stackPointsMap_pointOfScheme t₁ (V.W.inclusionOver X).left x).symm.trans ?_
        refine (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X V.W) _).trans ?_
        exact congrArg V.W.pointsMap (hfPtsEq T t₀ x).symm
      intro S y
      refine IntegralClosedSubstack.map_mem_of_genericPoint i.val (Y := X.X) f
        (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s) η hx ?_ ⟨op S⟩ y
      exact he.symm ▸ hmem
    erw [hzero, Int.cast_zero]

end HodgeAtoms.Stack

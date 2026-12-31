module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_principal_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_local_unit_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_sub_pullback_principal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a rational `k`-cycle `c` vanishes on every generator `E` whose pushforward `q_*[E]` has
nonzero `D`-coefficient, then `(q_* c) D = 0`. -/
private theorem coeff_q_pushforward_eq_zero_of_ord_eq_zero
    {K : Type u} [Field K]
    {A B : StackOver (Spec (CommRingCat.of K))}
    (hA : IsDeligneMumford A.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack A ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack A)
    (hB : IsDeligneMumford B.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack B ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack B)
    (q : StackOver.Hom A B) (hqprop : IsProperMorphismDMStacks hA hB q)
    (k : ℤ)
    (c : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 k)
    (D : {D : IntegralClosedSubstack B //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hzero : ∀ (E : {E : IntegralClosedSubstack A //
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      cyclePushforward hA hB q hqprop k (Finsupp.single E 1) D ≠ 0 → c E = 0) :
    cyclePushforward hA hB q hqprop k c D = 0 := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  rw [show (∑ x ∈ c.support, cyclePushforward hA hB q hqprop k (Finsupp.single x (c x))) D =
      ∑ x ∈ c.support, (cyclePushforward hA hB q hqprop k (Finsupp.single x (c x))) D from
    map_sum (Finsupp.applyAddHom D) _ _]
  apply Finset.sum_eq_zero
  intro E _
  have hsmul : Finsupp.single E (c E) = c E • Finsupp.single E (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hED : cyclePushforward hA hB q hqprop k (Finsupp.single E 1) D = 0
  · rw [hED, mul_zero]
  · rw [hzero E hED, zero_mul]

/-- Tensor-power scaling of `sectionOrder` along a morphism `φ : aW.source.X ⟶ aV.source.X`. -/
private theorem coeff_q_div_tensor_power_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X Y : StackOver B}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (φ : StackInGroupoids.Hom aW.source.X aV.source.X)
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (t₁ : rationalSection aV.source.X M)
    (N : ℕ) (hN : 1 ≤ N)
    (ht₁Pull : rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁ ≠
      zeroRationalSection aW.source.X
        (rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford M)) :
    ∃ (ht₁NPull : rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ
        (tensorPowerRationalSection M N t₁) ≠
        zeroRationalSection aW.source.X
          (rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford _)),
      ∀ (E : IntegralClosedSubstack aW.source),
        @sectionOrder _ _ _ _ X W aW _
          (isInvertible_rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford _
            (isInvertible_restrictScalars_of_isIso
              (structureSheafComparison aV.source.X).inv _
              (hM := isInvertible_nFoldSheafTensorPower
                (structureSheafCommRing aV.source.X.toSchPseudofunctor) _ N hN
                (hE := isInvertible_restrictScalars_of_isIso
                  (structureSheafComparison aV.source.X).hom M (hM := hM)))))
          (rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ
            (tensorPowerRationalSection M N t₁))
          ht₁NPull E =
          (N : ℤ) * @sectionOrder _ _ _ _ X W aW _
            (isInvertible_rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
              aV.sourceWhole.isDeligneMumford M hM)
            (rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
              aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁)
            ht₁Pull E := by
  have hMq := isInvertible_rationalSectionPullbackTarget φ
    aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford M hM
  have hMN := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison aV.source.X).inv _
    (hM := isInvertible_nFoldSheafTensorPower
      (structureSheafCommRing aV.source.X.toSchPseudofunctor) _ N hN
      (hE := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison aV.source.X).hom M (hM := hM)))
  have hMNq := isInvertible_rationalSectionPullbackTarget φ
    aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford _ hMN
  have hMqN := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison aW.source.X).inv _
    (hM := isInvertible_nFoldSheafTensorPower
      (structureSheafCommRing aW.source.X.toSchPseudofunctor) _ N hN
      (hE := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison aW.source.X).hom _ (hM := hMq)))
  obtain ⟨ι, hι⟩ := rationalSectionPullback_tensorPowerRationalSection
    φ aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford M N
    qPts hqPts hqPtsEq hPullQ t₁
  have htPullN := tensorPowerRationalSection_ne_zero
    aW.sourceWhole aW.source_is_whole _ hMq N hN _ ht₁Pull
  have ht₁NPull : rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ
      (tensorPowerRationalSection M N t₁) ≠
      zeroRationalSection aW.source.X
        (rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford _) := by
    rw [hι]
    exact rationalSectionMapIso_ne_zero ι _ htPullN
  have ordCongr : ∀ {L : SheafOfModules.{u + 1}
        (structureSheaf aW.source.X.toSchPseudofunctor)}
      (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
        aW.source.X.toSchPseudofunctor) L)
      {u v : rationalSection aW.source.X L}, u = v →
      ∀ (hu : u ≠ zeroRationalSection aW.source.X L)
        (hv : v ≠ zeroRationalSection aW.source.X L)
        (E : IntegralClosedSubstack aW.source),
        @sectionOrder _ _ _ _ X W aW L hL u hu E =
          @sectionOrder _ _ _ _ X W aW L hL v hv E := by
    intro L hL u v h hu hv E
    subst h
    rfl
  refine ⟨ht₁NPull, fun E => ?_⟩
  exact (ordCongr hMNq hι ht₁NPull (rationalSectionMapIso_ne_zero ι _ htPullN) E).trans
    ((@sectionOrder_rationalSectionMapIso _ _ _ _ X W aW _ _ hMqN hMNq ι _ htPullN E).trans
      (@sectionOrder_tensorPowerRationalSection _ _ _ _ X W aW _ hMq _ ht₁Pull N hN hMqN
        htPullN E))

private theorem coeff_q_ordV_pow
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {Y : StackOver B}
    (V : IntegralClosedSubstack Y)
    (aV : normalizationDatum Y V)
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (t₁ : rationalSection aV.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection aV.source.X M)
    (N : ℕ) (hN : 1 ≤ N)
    (hMN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison aV.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing aV.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison aV.source.X).hom).obj M) N).1))
    (ht₁N : tensorPowerRationalSection M N t₁ ≠
      zeroRationalSection aV.source.X _)
    (k : ℤ)
    (D : {D : IntegralClosedSubstack aV.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    (@sectionDivisor B inferInstance inferInstance inferInstance
      Y V aV _ hMN
      (tensorPowerRationalSection M N t₁) ht₁N k) D =
      (N : ℚ) * (@sectionDivisor B inferInstance inferInstance inferInstance
        Y V aV M hM t₁ ht₁ k) D := by
  simp only [sectionDivisor_apply]
  have h := @sectionOrder_tensorPowerRationalSection _ _ _ _ Y V aV M hM t₁ ht₁ N hN hMN ht₁N D.val
  exact (congrArg (Int.cast (R := ℚ)) h).trans (by rw [Int.cast_mul, Int.cast_natCast])

private theorem coeff_q_divW_pow
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (φ : StackInGroupoids.Hom aW.source.X aV.source.X)
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (t₁ : rationalSection aV.source.X M)
    (N : ℕ) (hN : 1 ≤ N)
    (ht₁Pull : rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁ ≠
      zeroRationalSection aW.source.X
        (rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford M))
    (k : ℤ) :
    ∃ (ht₁NPull : rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ
        (tensorPowerRationalSection M N t₁) ≠
        zeroRationalSection aW.source.X
          (rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford _)),
      @sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
        inferInstance X W aW _
        (isInvertible_rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford _
          (isInvertible_restrictScalars_of_isIso
            (structureSheafComparison aV.source.X).inv _
            (hM := isInvertible_nFoldSheafTensorPower
              (structureSheafCommRing aV.source.X.toSchPseudofunctor) _ N hN
              (hE := isInvertible_restrictScalars_of_isIso
                (structureSheafComparison aV.source.X).hom M (hM := hM)))))
        (rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ
          (tensorPowerRationalSection M N t₁))
        ht₁NPull k =
        (N : ℚ) • @sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
          inferInstance X W aW _
          (isInvertible_rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford M hM)
          (rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁)
          ht₁Pull k := by
  obtain ⟨ht₁NPull, hordW_pow⟩ := coeff_q_div_tensor_power_eq W V aW aV φ M hM
    qPts hqPts hqPtsEq hPullQ t₁ N hN ht₁Pull
  refine ⟨ht₁NPull, Finsupp.ext fun E => ?_⟩
  simp only [sectionDivisor_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (congrArg (Int.cast (R := ℚ)) (hordW_pow E.val)).trans
    (by rw [Int.cast_mul, Int.cast_natCast])

/-- The pushforward of a difference of section divisors is the same scalar times the difference downstairs. -/
private theorem coeff_q_diff_pushforward
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqprop : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (MN : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hMN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) MN)
    (t₁N t₂ : rationalSection aV.source.X MN)
    (ht₁N : t₁N ≠ zeroRationalSection aV.source.X MN)
    (ht₂ : t₂ ≠ zeroRationalSection aV.source.X MN)
 :
    let MNq := @rationalSectionPullbackTarget aW.source.X aV.source.X q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN
    let hMNq := @isInvertible_rationalSectionPullbackTarget aW.source.X aV.source.X q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN hMN
    let t₁NPull : rationalSection aW.source.X MNq :=
      @rationalSectionPullback aW.source.X aV.source.X q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ t₁N
    let t₂Pull : rationalSection aW.source.X MNq :=
      @rationalSectionPullback aW.source.X aV.source.X q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ t₂
    ∀ (ht₁NPull : @Ne (rationalSection aW.source.X MNq) t₁NPull (zeroRationalSection aW.source.X MNq))
      (ht₂Pull : @Ne (rationalSection aW.source.X MNq) t₂Pull (zeroRationalSection aW.source.X MNq)),
      cyclePushforward
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
          aW.sourceWhole.isFiniteType⟩
        ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
          aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
        (@sectionDivisor _ _ _ _ X W aW MNq hMNq t₁NPull ht₁NPull (m - 1) -
          @sectionDivisor _ _ _ _ X W aW MNq hMNq t₂Pull ht₂Pull (m - 1)) =
      ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          (genericStabilizerOrder X W : ℚ)) •
        (@sectionDivisor _ _ _ _ Y V aV MN hMN t₁N ht₁N (m - 1) -
          @sectionDivisor _ _ _ _ Y V aV MN hMN t₂ ht₂ (m - 1)) := by
  dsimp only
  intro ht₁NPull ht₂Pull
  have hsub := @sectionDivisor_pullback_generically_finite_coeff_q_sub_pullback_principal
    K _ X Y m hm1 W hWdim V hVdim factor aW aV q hqcomm MN hMN qPts hqPts hqPtsEq hPullQ
    t₁N t₂ ht₁N ht₂ ht₁NPull ht₂Pull
  obtain ⟨ψ, hψ, f, hsubV, hsubW⟩ := hsub
  rw [hsubW, hsubV]
  exact @sectionDivisor_pullback_generically_finite_coeff_q_principal_pushforward
    K _ X Y m hm1 W hWdim V hVdim factor d hCoarse aW aV q hqprop hqcomm ψ hψ f

/-- Given an invertible sheaf `MN` on `aV.source`, nonzero rational sections `t₁N, t₂` with
nonzero pullbacks along `q`, vanishing of `ord_D(t₂)` and `ord_E(q^* t₂)` over `D`, and the
`N`-scaling identities, deduce the `D`-coefficient projection formula by cancelling `N`. -/
private theorem coeff_q_finish_at_D
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqprop : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (MN : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hMN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) MN)
    (t₁N t₂ : rationalSection aV.source.X MN)
    (ht₁N : t₁N ≠ zeroRationalSection aV.source.X MN)
    (ht₂ : t₂ ≠ zeroRationalSection aV.source.X MN)
    (N : ℕ) (hN : 1 ≤ N)
    (D : {D : IntegralClosedSubstack aV.source //
      D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1})
    (vD : ℚ)
    (cW : rationalCycleGroupDMStack aW.source aW.sourceWhole.isDeligneMumford
      aW.sourceWhole.isSeparated aW.sourceWhole.isFiniteType (m - 1)) :
    let MNq := @rationalSectionPullbackTarget aW.source.X aV.source.X q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN
    let hMNq := @isInvertible_rationalSectionPullbackTarget aW.source.X aV.source.X q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN hMN
    let t₁NPull : rationalSection aW.source.X MNq :=
      @rationalSectionPullback aW.source.X aV.source.X q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ t₁N
    let t₂Pull : rationalSection aW.source.X MNq :=
      @rationalSectionPullback aW.source.X aV.source.X q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ t₂
    ∀ (ht₁NPull : @Ne (rationalSection aW.source.X MNq) t₁NPull (zeroRationalSection aW.source.X MNq))
      (ht₂Pull : @Ne (rationalSection aW.source.X MNq) t₂Pull (zeroRationalSection aW.source.X MNq)),
      @sectionOrder _ _ _ _ Y V aV MN hMN t₂ ht₂ D.val = 0 →
      (∀ (E : {E : IntegralClosedSubstack aW.source //
          E.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1}),
        cyclePushforward
          ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
            aW.sourceWhole.isFiniteType⟩
          ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
            aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
          (Finsupp.single E 1) D ≠ 0 →
        @sectionOrder _ _ _ _ X W aW MNq hMNq t₂Pull ht₂Pull E.val = 0) →
      (@sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
        inferInstance Y V aV MN hMN t₁N ht₁N (m - 1)) D = (N : ℚ) * vD →
      @sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
        inferInstance X W aW MNq hMNq t₁NPull ht₁NPull (m - 1) = (N : ℚ) • cW →
      cyclePushforward
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
          aW.sourceWhole.isFiniteType⟩
        ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
          aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1) cW D =
        ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          (genericStabilizerOrder X W : ℚ)) * vD := by
  intro MNq hMNq t₁NPull t₂Pull ht₁NPull ht₂Pull hordD_t₂ hordE_t₂ hdivV_pow hdivW_pow
  let hA : IsDeligneMumford aW.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack aW.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack aW.source :=
    ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
      aW.sourceWhole.isFiniteType⟩
  let hB : IsDeligneMumford aV.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack aV.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack aV.source :=
    ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
      aV.sourceWhole.isFiniteType⟩
  let cQ : ℚ := (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
    (genericStabilizerOrder X W : ℚ)
  have hdiff := @coeff_q_diff_pushforward K _ X Y m hm1 W hWdim V hVdim factor d hCoarse
    aW aV q hqprop hqcomm qPts hqPts hqPtsEq hPullQ MN hMN t₁N t₂ ht₁N ht₂
    ht₁NPull ht₂Pull
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := congrArg (fun z => z D) hdiff
  rw [map_sub, Finsupp.sub_apply] at h1
  conv_lhs at h1 =>
    arg 2
    rw [coeff_q_pushforward_eq_zero_of_ord_eq_zero hA hB q hqprop (m - 1) _ D
      (fun E hED => by
        simp only [sectionDivisor_apply]
        rw [hordE_t₂ E hED, Int.cast_zero])]
  rw [sub_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply] at h1
  conv_rhs at h1 =>
    arg 2
    arg 2
    simp only [sectionDivisor_apply]
    rw [hordD_t₂, Int.cast_zero]
  rw [sub_zero, hdivV_pow] at h1
  have h2 := congrArg (fun z => (cyclePushforward hA hB q hqprop (m - 1) z) D) hdivW_pow
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  apply mul_left_cancel₀ hNne
  exact h2.symm.trans (h1.trans (mul_left_comm cQ (N : ℚ) vD))

/-- Generic coefficient identity for an arbitrary invertible sheaf `M` on `aV.source` and nonzero
rational section `t₁` of `M` whose pullback along `q` is nonzero. -/
private theorem coeff_q_main_of_pullback
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (φ : StackInGroupoids.Hom aW.source.X aV.source.X)
    (hφ : φ = q.left)
    (hqprop : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (t₁ : rationalSection aV.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection aV.source.X M) :
    let Mq := rationalSectionPullbackTarget φ aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M
    let hMq := isInvertible_rationalSectionPullbackTarget φ
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford M hM
    let t₁Pull := rationalSectionPullback φ aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁
    ∀ (ht₁Pull : t₁Pull ≠ zeroRationalSection aW.source.X Mq),
    cyclePushforward
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
      (@sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
        inferInstance X W aW Mq hMq t₁Pull ht₁Pull (m - 1)) =
      ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          (genericStabilizerOrder X W : ℚ)) •
        @sectionDivisor (Spec (CommRingCat.of K)) inferInstance inferInstance
          inferInstance Y V aV M hM t₁ ht₁ (m - 1) := by
  subst hφ
  intro Mq hMq t₁Pull ht₁Pull
  apply Finsupp.ext
  intro D
  rw [Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨N, hN, t₂, ht₂, ht₂Pull, hordD_t₂, hordE_t₂⟩ :=
    sectionDivisor_pullback_generically_finite_coeff_q_local_unit_section
      m hm1 W V aW aV q hqprop M hM qPts hqPts hqPtsEq hPullQ D
  obtain ⟨ht₁NPull, hdivW_pow⟩ := coeff_q_divW_pow W V aW aV q.left M hM
    qPts hqPts hqPtsEq hPullQ t₁ N hN ht₁Pull (m - 1)
  have hMN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) _ :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison aV.source.X).inv _
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing aV.source.X.toSchPseudofunctor) _ N hN
        (hE := isInvertible_restrictScalars_of_isIso
          (structureSheafComparison aV.source.X).hom M (hM := hM)))
  have ht₁N : tensorPowerRationalSection M N t₁ ≠
      zeroRationalSection aV.source.X _ :=
    tensorPowerRationalSection_ne_zero
      aV.sourceWhole aV.source_is_whole M hM N hN t₁ ht₁
  have hdivV_pow := coeff_q_ordV_pow V aV M hM t₁ ht₁ N hN hMN ht₁N (m - 1) D
  exact @coeff_q_finish_at_D K _ X Y m hm1 W hWdim V hVdim factor d hCoarse aW aV q
    hqprop hqcomm qPts hqPts hqPtsEq hPullQ _ hMN
    (tensorPowerRationalSection M N t₁) t₂ ht₁N ht₂ N hN D _ _
    ht₁NPull ht₂Pull hordD_t₂ hordE_t₂ hdivV_pow hdivW_pow

/-- Coefficient identity along a lift of a proper dense-image morphism through supplied
normalizations: if `q : aW.source ⟶ aV.source` is proper and lies over `factor : W ⟶ V`, then
pushing the normalized section divisor of `factor^* s` forward along `q` multiplies the
normalized section divisor of `s` by `d · e(V) / e(W)`. -/
@[blueprint "section_divisor_pullback_generically_finite.coeff_q"]
theorem sectionDivisor_pullback_generically_finite_coeff_q
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (F : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) F)
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (hφ : φ = factor.left)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (s : rationalSection V.W.toStack F)
    (hs : s ≠ zeroRationalSection V.W.toStack F)
    (hsPull : rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack _)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqprop : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left)))):
    cyclePushforward
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
          aW.sourceWhole.isFiniteType⟩
        ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
          aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
        (firstChernNormalizedDivisor X W hWDM _
          (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
          _ hsPull aW (m - 1)) =
      ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          (genericStabilizerOrder X W : ℚ)) •
        (firstChernNormalizedDivisor Y V hVDM F hF s hs aV (m - 1)) := by
  rcases (by omega : m = 0 ∨ 1 ≤ m) with hm0 | hm1
  · subst hm0
    apply Finsupp.ext
    rintro ⟨T, -, hT⟩
    exact absurd hT (by norm_num)
  · obtain ⟨fV, hfV, hfVEq, hPullV, qPts, hqPts, hqPtsEq, hPullQ, hsV, ht₁Pull,
        hdivV, hdivW⟩ :=
      sectionDivisor_pullback_generically_finite_coeff_q_pullback_compat
        m hm1 W hWdim V hVdim factor F hF hWDM hVDM φ hφ fPts hfPts hfPtsEq hPullDense
        s hs hsPull aW aV q hqcomm
    rw [hdivV, hdivW]
    exact coeff_q_main_of_pullback m hm1 W hWdim V hVdim factor d hCoarse
      aW aV q q.left rfl hqprop hqcomm qPts hqPts hqPtsEq hPullQ _ _ _ hsV ht₁Pull

end HodgeAtoms.Stack

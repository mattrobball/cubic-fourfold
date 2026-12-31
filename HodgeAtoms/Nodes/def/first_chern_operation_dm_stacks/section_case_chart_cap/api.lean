module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_helpers
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_single
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Compute the cap on a component from the chart evaluation of its normalized section
and the pushforward of the unique possible component of the divisor. -/
theorem section_case_chart_cap
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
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
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop ⟨op T⟩
          ((((D.W.inclusionOver a.source).left.vcomp
            (a.nu.left.vcomp (V.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
      D = D₀)
    (hpt : ∃ pt, V.W.pointsMap pt ∉
      Set.range (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).pointsMap)
    (V_s : IntegralClosedSubstack X)
    (hVs : V_s.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hpush : cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
        hX (show a.source.toOver ⟶ X.toOver from a.nu ≫ ClosedSubstack.inclusionOver X V.W)
        (normalization_pushforward_proper X V a)
        k (Finsupp.single ⟨D₀, hd, hk⟩ 1) = Finsupp.single ⟨V_s, hVs, hk⟩ 1)
    (m : ℤ) (hm : k = m - 1) (c : sectionOrderChartEtale X V a D₀)
    (I : c.U.IdealSheafData) (hIne : I ≠ ⊥)
    (hImax : I.stalkIdeal c.u = IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u))
    (hI : ∀ (S : Scheme.{u}) (f : S ⟶ c.U), I ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop
          ⟨op S⟩ ((((c.p.vcomp a.nu.left).vcomp (V.W.inclusionOver X).left).app
            ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
    have hLInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
    let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX.1 hVDM L
    let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
    have _hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
        (hM := @isInvertible_restrictLineBundleToSubstack _ X hX.1 L hLInv V)
    let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX.1 F s V)
    let fPts := (points_map_continuous_existsUnique a.nu.left).choose
    let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
    let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
    let hPullDense := fun A hOpen hDense =>
      normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
    let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
    let r := rationalSectionRepresentative.pullback a.nu.left a.sourceWhole.isDeligneMumford
      hVDM LN fPts hfPts hfPtsEq hPullDense (rationalSectionRepresentativeOfHom LN σLN)
    (∀ (htop : r.denseOpen.val = Set.univ) (Lc : InvertibleSheaf c.U)
      (e : uliftModulePresheaf.{u + 1} _ Lc.obj.val ≅
        ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj Mq).val)
      (σ : Γ(Lc.obj, ⊤)),
      e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
        (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
          fun _ _ _ => by rw [htop]; trivial⟩) →
      ∀ (S : Scheme.{u}) (f : S ⟶ c.U), Lc.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop
          ⟨op S⟩ ((((c.p.vcomp a.nu.left).vcomp (V.W.inclusionOver X).left).app
            ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) →
    firstChernCapGenerator X hX L V m =
      rationalChowReindex (X := X.X) hm (closedSubstackFundamentalChowClass X hX V_s.W k) := by
  classical
  subst k
  intro hV hVDM L hLInv LV LN hLNInv σLN fPts hfPts hfPtsEq hPullDense Mq r heval
  have hs := section_case_global_section_ne_zero X hX.1 F s V hpt
  have hMq : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) Mq :=
      isInvertible_rationalSectionPullbackTarget a.nu.left
    a.sourceWhole.isDeligneMumford hVDM LN hLNInv
  have htop : r.denseOpen.val = Set.univ := by
    exact (rationalSectionRepresentative.pullback_domain a.nu.left
      a.sourceWhole.isDeligneMumford hVDM LN fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom LN σLN)).trans rfl
  obtain ⟨N, e, hN, _⟩ := sectionOrderChartTrivializationModule_exists X V a Mq D₀ c
  let Lc : InvertibleSheaf c.U := ⟨N, hN⟩
  let v := r.sectionData.val
    (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
      fun _ _ _ => by rw [htop]; trivial⟩)
  let σ : Γ(N, ⊤) := (e.inv.app (op ⊤) v).down
  have he : e.hom.app (op ⊤) (ULift.up σ) = v := by
    exact congr($(e.inv_hom_id).app (op ⊤) v)
  have hker (S : Scheme.{u}) (f : S ⟶ c.U) : Lc.zeroIdealSheaf σ ≤ f.ker ↔ I ≤ f.ker :=
    (heval htop Lc e σ he S f).trans (hI S f).symm
  have hideal : Lc.zeroIdealSheaf σ = I := by
    have h₁ := hker _ I.subschemeι
    have h₂ := hker _ (Lc.zeroIdealSheaf σ).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at h₁ h₂
    exact le_antisymm (h₁.mpr le_rfl) (h₂.mp le_rfl)
  have hne : σ ≠ 0 := fun h => hIne (hideal.symm.trans ((Lc.zeroIdealSheaf_eq_bot_iff σ).mpr h))
  have hmax : (Lc.zeroIdealSheaf σ).stalkIdeal c.u =
      IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u) := by rw [hideal, hImax]
  have hdiv := section_case_divisor_single X hX.1 F s V a (m - 1) hk D₀ hd huniq hs c r
    (rationalSectionPullback_quotMk a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      fPts hfPts hfPtsEq hPullDense (rationalSectionRepresentativeOfHom LN σLN)).symm
    htop Lc e σ hne he hmax
  refine (firstChernCapGenerator_eq_of_sectionDivisor X hX L V m
    (rationalSectionOfHom LN σLN) hs a).trans ?_
  rw [rationalChowReindex_rfl]
  refine Eq.trans ?_ (closedSubstackFundamentalChowClass_eq_quotient_single hX V_s (m - 1)
    ⟨hVs, hk⟩).symm
  have hu := rationalChowQuotientComparison X hX (m - 1)
  have hchoose : (rationalChowQuotientComparison X hX (m - 1)).choose =
      (rationalChowQuotientComparison X hX (m - 1)).exists.choose :=
    hu.unique hu.choose_spec.1 hu.exists.choose_spec
  rw [← hchoose]
  exact congrArg (fun z => (rationalChowQuotientComparison X hX (m - 1)).choose
    (Submodule.Quotient.mk z)) ((congrArg (cyclePushforward
      ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
      hX (show a.source.toOver ⟶ X.toOver from a.nu ≫ ClosedSubstack.inclusionOver X V.W)
      (normalization_pushforward_proper X V a) (m - 1)) hdiv).trans hpush)

end HodgeAtoms.Stack

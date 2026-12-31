module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_cap.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalization_arrow

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

/-- The global representative on a normalization chart cuts out the inverse
image of the original zero substack on all scheme tests. -/
@[blueprint "HodgeAtoms.Stack.section_case_normalization_evaluation"]
theorem section_case_normalization_evaluation
    {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X)
    (a : normalizationDatum X V)
    (D₀ : IntegralClosedSubstack a.source) (c : sectionOrderChartEtale X V a D₀) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
    let L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj F
    have hLInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
    let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX.1 hVDM L
    let LN : SheafOfModules.{1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison V.W.toStack).inv).obj LV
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
      (e : uliftModulePresheaf.{1} _ Lc.obj.val ≅
        ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj Mq).val)
      (σ : Γ(Lc.obj, ⊤)),
      e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
        (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
          fun _ _ _ => by rw [htop]; trivial⟩) →
      ∀ (S : Scheme.{0}) (f : S ⟶ c.U), Lc.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop
          ⟨op S⟩ ((((c.p.vcomp a.nu.left).vcomp (V.W.inclusionOver X).left).app
            ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) := by
  intro hV hVDM L hLInv LV LN hLNInv σLN fPts hfPts hfPtsEq hPullDense Mq r htop Lc e σ he
  refine (normalization_global_section_arrow X hX.1 F s V a).elim fun t ht => ?_
  refine ht.1.elim fun d => ?_
  refine section_case_zero_of_chart_section hX.1 F s a.sourceWhole.isDeligneMumford
    (a.nu.left.vcomp (ClosedSubstack.inclusionOver X V.W).left) c.p c.hp Lc σ Mq t d e ?_
  exact he.trans (ht.2 (zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤)
    (fun _ _ _ => by rw [htop]; trivial)).symm

end HodgeAtoms.Stack

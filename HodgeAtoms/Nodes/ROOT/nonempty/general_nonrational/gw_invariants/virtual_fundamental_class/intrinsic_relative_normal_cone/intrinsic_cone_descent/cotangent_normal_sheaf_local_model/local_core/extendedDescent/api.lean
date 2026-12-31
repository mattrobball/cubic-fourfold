module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.descTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_pasted
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
attribute [local instance] _root_.Child1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false in
/-- The extended comparison uses the pasted pullback isomorphism for the
canonical factorization through the inverse image of the ambient structure ring. -/
theorem ringedSquareToExtendedCotangent_pasted
    {CU CP CB CPcech CS : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS]
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((Sheaf.ringedInverseImage fp.geometric).obj RPcech)))] :
    let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let gβ := ringedToposMorphismOfRingMap fp.structureMap
    let pGeom : RingedToposMorphism RPcech Bring := ⟨fp.geometric, 𝟙 Bring⟩
    let LPcech := ringedToposCotangentComplex.{w} fdP
    let LP := (unboundedTotalDirectImage εP).obj LPcech
    let adjP := (derivedPullbackDirectImageAdjunction.{w} RP RPcech εP).derivedAdj
    let Aring := (ringedInverseImage fp.geometric).obj ((ringedInverseImage fdP.geometric).obj RS)
    let Lα := cotangentCochainComplexOfSheafMap.{w} αB
    ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp =
      (ringedToposDerivedPullbackSquareIso.{w} εP εB ηi fp cmp).hom.app LP ≫
      (ringedToposTotalLeftPullback RPcech RB fp).map (adjP.counit.app LPcech) ≫
      (ringedToposPastedPullbackComp pGeom gβ fp (ringedToposIsoSymm
        (ringedToposFactorizationIso fp))).inv.app LPcech ≫
      (ringedToposTotalLeftPullback Bring RB gβ).map
        (ringedToposCotangentMap.{w} fdP.structureMap αB pGeom (𝟙 Aring)
          (by rw [Category.comp_id, Category.id_comp])) ≫
      (ringedToposPullbackCochainComparison Bring RB gβ).app Lα := by
  intro Bring αB gβ pGeom LPcech LP adjP Aring Lα
  rw [chartFactor_pastedIso fp, NatTrans.comp_app, Category.assoc]
  rfl

attribute [local irreducible] ringedSquareToExtendedCotangent ringedToposTotalLeftPullback
  modulePullback ringedToposDerivedPullbackSquareIso ringedToposPullbackCochainComparison
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the map to the extended complex of differentials across
a compatible cube of ringed topoi. -/
theorem ringedSquareToExtendedCotangent_descend
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (q₁.comp Fm) (F.comp p₁)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    {Cn En : Type w} [SmallCategory Cn] [SmallCategory En]
    {Jn : GrothendieckTopology Cn} {Mn : GrothendieckTopology En}
    {Bn : Sheaf Jn CommRingCat.{w}} {Tn : Sheaf Mn CommRingCat.{w}}
    {Fn : RingedToposMorphism Tn Bn}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    {q₃ : RingedToposMorphism TA Tn} {q₄ : RingedToposMorphism Tn TB}
    {d₃ : RingedToposMorphism.Iso (F.comp p₃) (q₃.comp Fn)}
    {d₄ : RingedToposMorphism.Iso (q₄.comp F') (Fn.comp p₄)}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Jm AddCommGrpCat.{w}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Jn.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Jn AddCommGrpCat.{w}] [Jn.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [M.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify M AddCommGrpCat.{w}] [M.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [M'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify M' AddCommGrpCat.{w}] [M'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Mm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Mm AddCommGrpCat.{w}] [Mm.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Mn.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Mn AddCommGrpCat.{w}] [Mn.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf TB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Tm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Tn))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage Fm.geometric).obj Tm)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage F'.geometric).obj TB)))]
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    (st : RingedToposMorphism.Iso (q₁.comp q₂) (q₃.comp q₄))
    (h : RingedToposChartCellPastes δ (ringedToposIsoSymm d₁) d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ (ringedToposIsoSymm d₄) (σP.trans sq) (σQ.trans st))
    {V V' : Type w} [SmallCategory V] [SmallCategory V']
    {I : GrothendieckTopology V} {I' : GrothendieckTopology V'}
    {R : Sheaf I CommRingCat.{w}} {R' : Sheaf I' CommRingCat.{w}}
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [I'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify I' AddCommGrpCat.{w}] [I'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (a : RingedToposMorphism R Tm) (a' : RingedToposMorphism R' TB)
    (b : RingedToposMorphism R R') (e : RingedToposMorphism.Iso (a.comp q₂) (b.comp a')) :
    let B := (ringedInverseImage Fm.geometric).obj Tm
    let B' := (ringedInverseImage F'.geometric).obj TB
    let i := ringedToposMorphismOfRingMap Fm.structureMap
    let i' := ringedToposMorphismOfRingMap F'.structureMap
    let α := (ringedInverseImage Fm.geometric).map a.structureMap
    let α' := (ringedInverseImage F'.geometric).map a'.structureMap
    let l : RingedToposMorphism Tm B := ⟨Fm.geometric, 𝟙 B⟩
    let l' : RingedToposMorphism TB B' := ⟨F'.geometric, 𝟙 B'⟩
    let X := cotangentCochainComplexOfSheafMap.{w} α
    let X' := cotangentCochainComplexOfSheafMap.{w} α'
    let u := ringedToposCotangentMap a.structureMap α l (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    let u' := ringedToposCotangentMap a'.structureMap α' l' (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    let m := ringedToposPastedPullbackComp l i Fm (ringedToposIsoSymm (ringedToposFactorizationIso Fm))
    let m' := ringedToposPastedPullbackComp l' i' F' (ringedToposIsoSymm (ringedToposFactorizationIso F'))
    let K := ringedToposCotangentComplex.{w} a
    let K' := ringedToposCotangentComplex.{w} a'
    let r := m.inv.app K ≫ (ringedToposTotalLeftPullback B Bm i).map u ≫
      (ringedToposPullbackCochainComparison B Bm i).app X
    let r' := m'.inv.app K' ≫ (ringedToposTotalLeftPullback B' RB i').map u' ≫
      (ringedToposPullbackCochainComparison B' RB i').app X'
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i').choose
    ∀ (z : (ringedToposTotalLeftPullback Bm RB p₂).obj (DerivedCategory.Q.obj
        (((modulePullback B Bm i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ⟶
      DerivedCategory.Q.obj (((modulePullback B' RB i').mapHomologicalComplex (ComplexShape.up ℤ)).obj X')),
    (ringedToposTotalLeftPullback Bm RB p₂).map r ≫ z =
      (ringedToposDerivedPullbackSquareIso Fm F' q₂ p₂ d₂).inv.app K ≫
      (ringedToposTotalLeftPullback TB RB F').map (ringedToposCotangentBaseChange a a' b q₂ e) ≫ r' →
    let X₀ := (unboundedTotalDirectImage q₁).obj (ringedToposCotangentComplex.{w} a)
    let j := ringedToposCotangentDescendedMap q₁ q₄ q₃ q₂ b a a' st e
    (ringedToposTotalLeftPullback Bm RB p₂).map
        (ringedSquareToExtendedCotangent Fm a q₁ p₁ F d₁) ≫ z =
      (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app
          ((ringedToposTotalLeftPullback TA RA F).obj X₀) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map
        ((ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).inv.app X₀ ≫
          (ringedToposTotalLeftPullback Tn Bn Fn).map j) ≫
      ringedSquareToExtendedCotangent F' a' q₄ p₄ Fn d₄ := by
  intro B B' i i' α α' l l' X X' u u' m m' K K' r r' ai ai' z hz X₀ j
  rw [ringedSquareToExtendedCotangent_pasted, ringedSquareToExtendedCotangent_pasted]
  exact ringedToposCotangentDescendedMap_transport sq st h h' a a' b e r r' z hz
end HodgeAtoms.Stack.CotangentLocal

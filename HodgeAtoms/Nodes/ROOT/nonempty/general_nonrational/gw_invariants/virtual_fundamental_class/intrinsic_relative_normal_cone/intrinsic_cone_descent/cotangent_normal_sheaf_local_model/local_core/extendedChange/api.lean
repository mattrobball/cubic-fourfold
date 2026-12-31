module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendedDescent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendedSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
attribute [local instance] _root_.Child1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option backward.isDefEq.respectTransparency true in
/-- Naturality of the map to the extended complex of differentials across
a compatible cube of ringed topoi. -/
theorem ringedSquareToExtendedCotangent_change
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
    let c := RingedToposMorphism.squareBaseRingMap a a' b q₂ e
    let f := Fm
    let f' := F'
    let g := p₂
    let φ := a.structureMap
    let φ' := a'.structureMap
    let B := (ringedInverseImage f.geometric).obj Tm
    let B' := (ringedInverseImage f'.geometric).obj TB
    let i := ringedToposMorphismOfRingMap f.structureMap
    let i' := ringedToposMorphismOfRingMap f'.structureMap
    let bb := (RingedToposMorphism.squareBaseRingMap f f' q₂ g d₂).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, bb⟩
    let p : RingedToposMorphism B RB := ⟨g.geometric, bb ≫ f'.structureMap⟩
    let α := (ringedInverseImage f.geometric).map φ
    let α' := (ringedInverseImage f'.geometric).map φ'
    let d := (inverseImageCompositionComparison f.geometric g.geometric).inv.app ((ringedInverseImage a.geometric).obj R) ≫
      (inverseImageTwoMorphismComparison d₂.toGeometricIso).hom.app ((ringedInverseImage a.geometric).obj R) ≫
      (inverseImageCompositionComparison q₂.geometric f'.geometric).hom.app ((ringedInverseImage a.geometric).obj R) ≫
      (ringedInverseImage f'.geometric).map c.1
    ∀ (hd : (ringedInverseImage v.geometric).map α ≫ v.structureMap = d ≫ α')
      (σ : RingedToposMorphism.Iso p (i.comp g)) (ρ : RingedToposMorphism.Iso p (v.comp i')),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    ρ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i').choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ v).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (i.comp g)).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (v.comp i')).choose
    let X := cotangentCochainComplexOfSheafMap.{w} α
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso ρ).trans (modulePullbackCompIso v i')).symm (ComplexShape.up ℤ)
    let W := (modulePullback B' RB i').mapHomologicalComplex (ComplexShape.up ℤ)
    let z := (ringedToposPullbackCochainComparison Bm RB g).app
        (((modulePullback B Bm i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      DerivedCategory.Q.map (r.hom.app X ≫ t.inv.app X ≫
        W.map (cotangentTransferComplexMap α α' v d hd))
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
  refine fun hd σ ρ hσ hρ => ?_
  let c := RingedToposMorphism.squareBaseRingMap a a' b q₂ e
  exact ringedSquareToExtendedCotangent_descend sq st h h' a a' b e _
    (extendedCotangent_square Fm F' q₂ p₂ d₂ a.structureMap a'.structureMap c.1 c.2 hd σ ρ hσ hρ)
end HodgeAtoms.Stack.CotangentLocal

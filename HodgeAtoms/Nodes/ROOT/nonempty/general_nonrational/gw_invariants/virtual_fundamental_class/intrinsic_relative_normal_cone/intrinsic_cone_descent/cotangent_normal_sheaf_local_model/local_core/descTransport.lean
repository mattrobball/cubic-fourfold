module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cubeTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
attribute [local instance] _root_.Child1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the two counit comparisons under descent along a cube,
given compatibility on the total sites. -/
theorem ringedToposCotangentDescendedMap_transport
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
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    (st : RingedToposMorphism.Iso (q₁.comp q₂) (q₃.comp q₄))
    (h : RingedToposChartCellPastes δ (ringedToposIsoSymm d₁) d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ (ringedToposIsoSymm d₄) (σP.trans sq) (σQ.trans st))
    {V V' : Type w} [SmallCategory V] [SmallCategory V']
    {I : GrothendieckTopology V} {I' : GrothendieckTopology V'}
    {R : Sheaf I CommRingCat.{w}} {R' : Sheaf I' CommRingCat.{w}}
    (a : RingedToposMorphism R Tm) (a' : RingedToposMorphism R' TB)
    (b : RingedToposMorphism R R') (e : RingedToposMorphism.Iso (a.comp q₂) (b.comp a')) :
    let K := ringedToposCotangentComplex.{w} a
    let K' := ringedToposCotangentComplex.{w} a'
    let X := (unboundedTotalDirectImage q₁).obj K
    let X' := (unboundedTotalDirectImage q₄).obj K'
    let c := (derivedPullbackDirectImageAdjunction.{w} TA Tm q₁).derivedAdj.counit.app K
    let c' := (derivedPullbackDirectImageAdjunction.{w} Tn TB q₄).derivedAdj.counit.app K'
    let γ := ringedToposCotangentBaseChange.{w} a a' b q₂ e
    let i := ringedToposCotangentDescendedMap q₁ q₄ q₃ q₂ b a a' st e
    let P := ringedToposTotalLeftPullback Bm RB p₂
    let U := ringedToposTotalLeftPullback Bn RB p₄
    let L := ringedToposTotalLeftPullback Tm Bm Fm
    let L' := ringedToposTotalLeftPullback TB RB F'
    let θ := ringedToposDerivedPullbackSquareIso Fm F' q₂ p₂ d₂
    ∀ {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf Bm))}
      {Y' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf RB))}
      (r : L.obj K ⟶ Y) (r' : L'.obj K' ⟶ Y') (y : P.obj Y ⟶ Y'),
    P.map r ≫ y = θ.inv.app K ≫ L'.map γ ≫ r' →
    P.map ((ringedToposDerivedPullbackSquareIso q₁ p₁ F Fm d₁).hom.app X ≫ L.map c ≫ r) ≫ y =
    (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app
          ((ringedToposTotalLeftPullback TA RA F).obj X) ≫
      U.map ((ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).inv.app X ≫
        (ringedToposTotalLeftPullback Tn Bn Fn).map i) ≫
      (ringedToposDerivedPullbackSquareIso q₄ p₄ Fn F' d₄).hom.app X' ≫ L'.map c' ≫ r' := by
  intro K K' X X' c c' γ i P U L L' θ Y Y' r r' y hy
  let A := (derivedPullbackDirectImageAdjunction.{w} Tn TB q₄).derivedAdj
  let E := ringedToposTotalLeftPullback Tn TB q₄
  let G := ringedToposTotalLeftPullback Tm TB q₂
  let D := ringedToposDerivedPullbackSquareIso q₄ p₄ Fn F' d₄
  let S := ringedToposDerivedPullbackSquareIso q₁ q₄ q₃ q₂ st
  have hc : E.map i ≫ c' = S.hom.app X ≫ G.map c ≫ γ := by
    unfold i
    rw [ringedToposCotangentDescendedMap_apply]
    exact (A.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have H := ringedToposDerivedPullbackSquare_transport sq st h h' X
  have hn := θ.inv.naturality c
  have hd := D.hom.naturality i
  simp only [Functor.comp_map] at hn hd
  rw [P.map_comp, P.map_comp, U.map_comp]
  simp only [Category.assoc]
  erw [hy, reassoc_of% hn, reassoc_of% H, reassoc_of% hd]
  erw [← L'.map_comp_assoc _ c', hc, L'.map_comp (S.hom.app X) (G.map c ≫ γ),
    L'.map_comp (G.map c) γ]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack.CotangentLocal

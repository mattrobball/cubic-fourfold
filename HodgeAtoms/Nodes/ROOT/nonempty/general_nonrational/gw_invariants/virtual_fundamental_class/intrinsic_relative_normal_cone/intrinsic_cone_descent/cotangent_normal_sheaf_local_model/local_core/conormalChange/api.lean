module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendedChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.baseChangeCube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.descendRinged
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringDerived.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
attribute [local instance] _root_.Child1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


attribute [local irreducible] ringedInverseImage modulePullback ringedToposTotalLeftPullback
  ringedToposDerivedPullbackSquareIso
set_option backward.isDefEq.respectTransparency true in
/-- A comparison of conormal models descends from a cube of charts and
compatible smooth and closed projections. -/
theorem isRingedSquareConormalModel_change
    {C C' Cm E E' Em : Type (w+1)} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w+1}} {RB : Sheaf J' CommRingCat.{w+1}}
    {Bm : Sheaf Jm CommRingCat.{w+1}} {TA : Sheaf M CommRingCat.{w+1}}
    {TB : Sheaf M' CommRingCat.{w+1}} {Tm : Sheaf Mm CommRingCat.{w+1}}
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
    {Cn En : Type (w+1)} [SmallCategory Cn] [SmallCategory En]
    {Jn : GrothendieckTopology Cn} {Mn : GrothendieckTopology En}
    {Bn : Sheaf Jn CommRingCat.{w+1}} {Tn : Sheaf Mn CommRingCat.{w+1}}
    {Fn : RingedToposMorphism Tn Bn}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    {q₃ : RingedToposMorphism TA Tn} {q₄ : RingedToposMorphism Tn TB}
    {d₃ : RingedToposMorphism.Iso (F.comp p₃) (q₃.comp Fn)}
    {d₄ : RingedToposMorphism.Iso (q₄.comp F') (Fn.comp p₄)}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasSheafify J' AddCommGrpCat.{w+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasSheafify Jm AddCommGrpCat.{w+1}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [Jn.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify Jn AddCommGrpCat.{w+1}] [Jn.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [M.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify M AddCommGrpCat.{w+1}] [M.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [M'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify M' AddCommGrpCat.{w+1}] [M'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [Mm.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify Mm AddCommGrpCat.{w+1}] [Mm.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [Mn.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify Mn AddCommGrpCat.{w+1}] [Mn.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf RA))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf RB))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf Bn))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf TA))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf TB))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf Tm))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf Tn))]
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    (st : RingedToposMorphism.Iso (q₁.comp q₂) (q₃.comp q₄))
    (h : RingedToposChartCellPastes δ (ringedToposIsoSymm d₁) d₂ σP σQ)
    (h' : RingedToposChartCellPastes δ d₃ (ringedToposIsoSymm d₄) (σP.trans sq) (σQ.trans st))
    {V V' : Type (w+1)} [SmallCategory V] [SmallCategory V']
    {I : GrothendieckTopology V} {I' : GrothendieckTopology V'}
    {R : Sheaf I CommRingCat.{w+1}} {R' : Sheaf I' CommRingCat.{w+1}}
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [I'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify I AddCommGrpCat.{w+1}] [I.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [HasWeakSheafify I' AddCommGrpCat.{w+1}] [I'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    (a : RingedToposMorphism R Tm) (a' : RingedToposMorphism R' TB)
    (b : RingedToposMorphism R R') (e : RingedToposMorphism.Iso (a.comp q₂) (b.comp a'))
    {U U' : Type (w+1)} [SmallCategory U] [SmallCategory U']
    {N : GrothendieckTopology U} {N' : GrothendieckTopology U'}
    [N.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [N'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify N AddCommGrpCat.{w+1}] [N.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [HasWeakSheafify N' AddCommGrpCat.{w+1}] [N'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    {S : Sheaf N CommRingCat.{w+1}} {S' : Sheaf N' CommRingCat.{w+1}}
    (r : RingedToposMorphism S Bm) (r' : RingedToposMorphism S' RB)
    (l : RingedToposMorphism R S) (l' : RingedToposMorphism R' S')
    (m : RingedToposMorphism S S')
    (δI : RingedToposMorphism.Iso (a.comp Fm) (l.comp r))
    (δJ : RingedToposMorphism.Iso (a'.comp F') (l'.comp r'))
    (μ : RingedToposMorphism.Iso (r.comp p₂) (m.comp r'))
    {K G : SheafOfModules.{w+1} (ringCatSheaf RA)}
    {K' G' : SheafOfModules.{w+1} (ringCatSheaf Bn)}
    (d : K ⟶ G) (d' : K' ⟶ G')
    (k : (modulePullback RA Bn p₃).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d') :
    let L := (unboundedTotalDirectImage q₁).obj (ringedToposCotangentComplex.{w+1} a)
    let L' := (unboundedTotalDirectImage q₄).obj (ringedToposCotangentComplex.{w+1} a')
    let A := squareBaseRingMap a a' b q₂ e
    let B := squareBaseRingMap r r' m p₂ μ
    let V := squareBaseRingMap a r l Fm δI
    let V' := squareBaseRingMap a' r' l' F' δJ
    let Z := (ringedInverseImage a.geometric).obj R
    let u := (inverseImageCompositionComparison Fm.geometric p₂.geometric).inv.app Z ≫
      (inverseImageTwoMorphismComparison d₂.toGeometricIso).hom.app Z ≫
      (inverseImageCompositionComparison q₂.geometric F'.geometric).hom.app Z ≫
      (ringedInverseImage F'.geometric).map A.1
    u ≫ V'.1 = (ringedInverseImage p₂.geometric).map V.1 ≫ B.1 →
    ∀ (sm : (ringedToposTotalLeftPullback TA RA F).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G)
      (sm' : (ringedToposTotalLeftPullback Tn Bn Fn).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj G')
      (cl : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{w+1} F) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (cl' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{w+1} Fn) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K')⟦(1 : ℤ)⟧)
      (χ : (unboundedTotalDirectImage p₁).obj (ringedToposCotangentComplex.{w+1} r) ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : (unboundedTotalDirectImage p₄).obj (ringedToposCotangentComplex.{w+1} r') ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d'))),
    isRingedSquareConormalModel Fm l a r q₁ p₁ F δI d₁ d sm cl χ →
    isRingedSquareConormalModel F' l' a' r' q₄ p₄ Fn δJ d₄ d' sm' cl' χ' →
    let P := ringedToposTotalLeftPullback RA Bn p₃
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K
    let π' := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl'.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K'
    P.map π ≫ ringedToposSinglePullbackComparison p₃ (-1) K ≫
      (DerivedCategory.singleFunctor _ (-1)).map k.left = ringedToposCotangentBaseChange F Fn q₃ p₃ d₃ ≫ π' →
    P.map sm.hom ≫ ringedToposSinglePullbackComparison p₃ 0 G ≫
      (DerivedCategory.singleFunctor _ 0).map k.right =
      (ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).inv.app L ≫
        (ringedToposTotalLeftPullback Tn Bn Fn).map (ringedToposCotangentDescendedMap q₁ q₄ q₃ q₂ b a a' st e) ≫ sm'.hom →
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₃).choose
    P.map χ ≫ (ringedToposPullbackCochainComparison RA Bn p₃).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback RA Bn p₃) (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map k) =
      ringedToposCotangentDescendedMap p₁ p₄ p₃ p₂ m r r' sq μ ≫ χ' := by
  refine fun he sm sm' cl cl' χ χ' h₁ h₂ hcl hsm => ?_
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₁).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₂).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₃).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₄).choose
  let τ := (modulePullbackCompIso p₁ p₂).inv ≫ (modulePullbackTwoIso sq).hom ≫ (modulePullbackCompIso p₃ p₄).hom
  let z := ((Functor.mapArrowFunctor _ _).map τ).app (Arrow.mk d) ≫ (modulePullback Bn RB p₄).mapArrow.map k
  refine h₁.2.2.2.2.2.2.elim fun x₁ hx₁ => ?_
  refine hx₁.elim fun j₁ hj₁ => ?_
  refine hj₁.elim fun β₁ hb₁ => ?_
  refine hb₁.elim fun c₁ hc₁ => ?_
  refine hc₁.elim fun y₁ hy₁ => ?_
  refine h₂.2.2.2.2.2.2.elim fun x₂ hx₂ => ?_
  refine hx₂.elim fun j₂ hj₂ => ?_
  refine hj₂.elim fun β₂ hb₂ => ?_
  refine hb₂.elim fun c₂ hc₂ => ?_
  refine hc₂.elim fun y₂ hy₂ => ?_
  refine descendRingedConormalSquare p₁ p₄ p₃ p₂ m r r' sq μ k z rfl rfl χ χ' y₁ y₂
    hy₁.2.2.2.2.2 hy₂.2.2.2.2.2 h₂.2.2.2.2.2.1 h₂.2.2.2.2.1 ?_
  let V := squareBaseRingMap a r l Fm δI
  let V' := squareBaseRingMap a' r' l' F' δJ
  let A := squareBaseRingMap a a' b q₂ e
  let B := squareBaseRingMap r r' m p₂ μ
  let T := squareBaseRingMap Fm F' q₂ p₂ d₂
  let : IsIso V.1 := h₁.1
  have ha := squareBaseRingMap_precomposition Fm F' q₂ p₂ d₂ a.structureMap a'.structureMap A.1 A.2
  let D1 := ringCatSheaf ((ringedInverseImage Fm.geometric).obj Tm)
  let := HodgeAtoms.derivedSheafLocallySmall D1
  let : HasDerivedCategory.{w+1} (SheafOfModules.{w+1} D1) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{w+1} D1) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let D2 := ringCatSheaf ((ringedInverseImage F'.geometric).obj TB)
  let := HodgeAtoms.derivedSheafLocallySmall D2
  let : HasDerivedCategory.{w+1} (SheafOfModules.{w+1} D2) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{w+1} D2) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  refine ringMapSquareDerived _ _ _ _ p₂ r.structureMap r'.structureMap V.1 V'.1 V.2 V'.2
    _ T.1 ha T.2 B.1 B.2 he ((modulePullback RA Bm p₁).map d) ((modulePullback Bn RB p₄).map d') j₁ j₂ z hy₁.2.1 hy₂.2.1 ?_ x₁ x₂ c₁ c₂
    hy₁.2.2.2.1 hy₂.2.2.2.1 y₁ y₂ hy₁.2.2.2.2.1 hy₂.2.2.2.2.1 ?_
  · let : IsIso (ringedToposCotangentBaseChange F Fm q₁ p₁ (ringedToposIsoSymm d₁)) := h₁.2.2.2.1
    exact ringedSquare_closed_transition p₁ p₄ p₃ p₂ sq k.left z.left rfl
      (X := ringedToposCotangentComplex F) (Y := ringedToposCotangentComplex Fm) _ _ j₁ β₁ j₂ β₂
      _ _ _ _ hy₁.2.2.1 hy₂.2.2.1 hcl (ringedToposCotangentBaseChange_cube sq h h')
  · refine fun σ ρ hσ hρ => ?_
    let : IsIso (ringedSquareToExtendedCotangent Fm a q₁ p₁ F d₁) := h₁.2.2.1
    refine Eq.trans ?_ (Category.assoc _ _ (DerivedCategory.Q.map x₂))
    refine ringedSquare_projection_transition p₁ p₄ p₃ p₂ sq 0 k.right z.right rfl sm.hom sm'.hom
      (DerivedCategory.Q.map x₁) (DerivedCategory.Q.map x₂) _ _ _ _ ?_ ?_ ?_
      (ringedSquareToExtendedCotangent_change sq st h h' a a' b e ha σ ρ hσ hρ)
    · have hh := hy₁.1
      simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_inv, NatTrans.id_app] at hh
      erw [Category.comp_id] at hh
      exact hh
    · have hh := hy₂.1
      simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_inv, NatTrans.id_app] at hh
      erw [Category.comp_id] at hh
      exact hh
    · rw [Category.assoc]
      exact hsm
end HodgeAtoms.Stack.CotangentLocal

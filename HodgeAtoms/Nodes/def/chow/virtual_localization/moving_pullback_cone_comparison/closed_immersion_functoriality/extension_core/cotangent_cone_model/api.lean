module
public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cotangent_cone_model
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cotangent_cone_model
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_descsquare
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.site_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.square_cochain
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.descTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w
open CochainComplex DerivedCategory
open CotangentLocal RingedToposMorphism
attribute [local irreducible] ringedInverseImage
set_option cleanup.letToHave false in
theorem CotangentConeModel.compare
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
    [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify Jm AddCommGrpCat.{w}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w}]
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
    (b : RingedToposMorphism R R') (e : RingedToposMorphism.Iso (a.comp q₂) (b.comp a'))
    [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    {V₁ V₂ : Type w} [SmallCategory V₁] [SmallCategory V₂]
    {I₁ : GrothendieckTopology V₁} {I₂ : GrothendieckTopology V₂}
    {R₁ : Sheaf I₁ CommRingCat.{w}} {R₂ : Sheaf I₂ CommRingCat.{w}}
    (s : RingedToposMorphism R₁ Bm) (s' : RingedToposMorphism R₂ RB)
    (b₁ : RingedToposMorphism R R₁) (b₂ : RingedToposMorphism R' R₂)
    (t : RingedToposMorphism R₁ R₂)
    (e₁ : RingedToposMorphism.Iso (a.comp Fm) (b₁.comp s))
    (e₂ : RingedToposMorphism.Iso (a'.comp F') (b₂.comp s'))
    (et : RingedToposMorphism.Iso (s.comp p₂) (t.comp s'))
    (he :
      let A := (ringedInverseImage a.geometric).obj R
      ((inverseImageCompositionComparison Fm.geometric p₂.geometric).inv.app A ≫
        (inverseImageTwoMorphismComparison d₂.toGeometricIso).hom.app A ≫
        (inverseImageCompositionComparison q₂.geometric F'.geometric).hom.app A ≫
        (ringedInverseImage F'.geometric).map (squareBaseRingMap a a' b q₂ e).val) ≫
        (squareBaseRingMap a' s' b₂ F' e₂).val =
      (ringedInverseImage p₂.geometric).map (squareBaseRingMap a s b₁ Fm e₁).val ≫
        (squareBaseRingMap s s' t p₂ et).val)
    {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf RA)) ℤ}
    {X' Y' : CochainComplex (SheafOfModules.{w} (ringCatSheaf Bn)) ℤ}
    (l : X ⟶ Y) (l' : X' ⟶ Y') :
    let D := ringedToposTotalLeftPullback RA Bn p₃
    let L := ringedToposTotalLeftPullback TA RA F
    let L' := ringedToposTotalLeftPullback Tn Bn Fn
    let U := ringedToposTotalLeftPullback Bn RB p₄
    let H := unboundedTotalDirectImage p₁
    let H' := unboundedTotalDirectImage p₄
    let K := (unboundedTotalDirectImage q₁).obj (ringedToposCotangentComplex.{w} a)
    let K' := (unboundedTotalDirectImage q₄).obj (ringedToposCotangentComplex.{w} a')
    let Z := ringedToposCotangentComplex.{w} Fm
    let Z' := ringedToposCotangentComplex.{w} F'
    let N := ringedToposCotangentComplex.{w} s
    let N' := ringedToposCotangentComplex.{w} s'
    let P := modulePullback RA Bn p₃
    let J := modulePullback Bm RB p₂
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₃).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₂).choose
    let R₀ := P.mapHomologicalComplex (ComplexShape.up ℤ)
    let T₀ := J.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (x : Q.obj X ≅ L.obj K) (y : Q.obj Y ≅ H.obj N)
      (x' : Q.obj X' ≅ L'.obj K') (y' : Q.obj Y' ≅ H'.obj N')
      (π : Q.obj (mappingCone l) ⟶ H.obj Z) (π' : Q.obj (mappingCone l') ⟶ H'.obj Z'),
    CotangentConeModel q₁ p₁ F Fm b₁ a s d₁ e₁ l x y π →
    CotangentConeModel q₄ p₄ Fn F' b₂ a' s' d₄ e₂ l' x' y' π' →
    ∀ (i : Q ⋙ D ≅ R₀ ⋙ Q) (j : Q ⋙ ringedToposTotalLeftPullback Bm RB p₂ ≅ T₀ ⋙ Q),
    i.hom = ringedToposPullbackCochainComparison RA Bn p₃ →
    j.hom = ringedToposPullbackCochainComparison Bm RB p₂ →
    U.Additive →
    IsIso ((derivedPullbackDirectImageAdjunction.{w} Bn RB p₄).derivedAdj.counit.app Z') →
    (∀ W, Function.Bijective (fun m : W ⟶ Q.obj Y' => U.map m)) →
    (∀ W, Function.Injective (fun m : W ⟶ H'.obj Z' => U.map m)) →
    let m := (ringedToposDerivedPullbackSquareIso F Fn q₃ p₃ d₃).inv.app K ≫
      L'.map (ringedToposCotangentDescendedMap q₁ q₄ q₃ q₂ b a a' st e)
    let n := ringedToposCotangentDescendedMap p₁ p₄ p₃ p₂ t s s' sq et
    let r := ringedToposCotangentDescendedMap p₁ p₄ p₃ p₂ q₂ Fm F' sq d₂
    ∃ c, CoherentConeMap (R₀.map l) l'
      ((i.app X).inv ≫ D.map x.hom ≫ m ≫ x'.inv)
      ((i.app Y).inv ≫ D.map y.hom ≫ n ≫ y'.inv) c ∧
      c ≫ π' = Q.map (mappingCone.mapHomologicalComplexIso l P).inv ≫
        (i.app (mappingCone l)).inv ≫ D.map π ≫ r := by
  intro D L L' U H H' K K' Z Z' N N' P J₀ R₀ T₀ x y x' y' π π' h₁ h₂ i j hi hj hu hz full faith m n r
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₃).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₂).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₁).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₄).choose
  obtain ⟨loc,hs,hk,hn,hm,ι,hι,c,hc,hπ⟩ := h₁
  obtain ⟨loc',hs',hk',hn',hm',ι',hι',c',hc',hπ'⟩ := h₂
  let k := asIso (squareBaseRingMap a s b₁ Fm e₁).val
  let k' := asIso (squareBaseRingMap a' s' b₂ F' e₂).val
  obtain ⟨u,v,w,hw,ha,hb,hh⟩ := coneSpecialization_siteSquare Fm F' q₂ p₂ d₂ a.structureMap
    a'.structureMap _ (squareBaseRingMap a a' b q₂ e).property s.structureMap s'.structureMap
    k k' (squareBaseRingMap a s b₁ Fm e₁).property.symm (squareBaseRingMap a' s' b₂ F' e₂).property.symm
    _ (squareBaseRingMap s s' t p₂ et).property hs hs' he j hj
  let σ := (modulePullbackCompIso p₃ p₄).symm ≪≫
    (modulePullbackTwoIso.{w} (R := RA) (S := RB) (f := p₁.comp p₂) (f' := p₃.comp p₄) sq).symm ≪≫
      modulePullbackCompIso p₁ p₂
  let τ := ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq
  let adj := (derivedPullbackDirectImageAdjunction.{w} RA Bm p₁).derivedAdj
  let adj' := (derivedPullbackDirectImageAdjunction.{w} Bn RB p₄).derivedAdj
  let z := asIso (adj'.counit.app Z')
  let bZ := ringedToposCotangentBaseChange Fm F' q₂ p₂ d₂
  refine CoherentConeMap.descendSquare P (modulePullback _ _ p₄) (modulePullback _ _ p₁) J₀
    σ i ι' ι j τ l ?_ _ _ hc hw π
    (coneSpecialization_ringedProjection ((ringedInverseImage Fm.geometric).map a.structureMap) Fm.structureMap hs).choose
    (coneSpecialization_ringedProjection ((ringedInverseImage F'.geometric).map a'.structureMap) F'.structureMap hs').choose
    (adj.counit.app Z) bZ ?_ ?_
    l' π' z _ _ c' hc' ?_ full faith (D.map x.hom ≫ m ≫ x'.inv)
    (D.map y.hom ≫ n ≫ y'.inv) r ?_ ?_ ?_
  · intro W
    have eq := coneSpecialization_squareCochain p₁ p₄ p₃ p₂ sq W
    rw [← hi, ← hj, ← hι, ← hι'] at eq
    exact eq
  · exact hπ.trans (Category.assoc _ _ _)
  · unfold bZ
    rw [ringedToposCotangentBaseChange_def]
    exact hh
  · exact hπ'.trans (Category.assoc _ _ _)
  · have ha' := ringedToposCotangentDescendedMap_transport sq st h h' a a' b e
      (coneSpecialization_compositionIso Fm a.structureMap).choose.hom
      (coneSpecialization_compositionIso F' a'.structureMap).choose.hom
      ((j.app (Arrow.mk (ringedCotangentCompositionChainMap
        ((ringedInverseImage Fm.geometric).map a.structureMap) Fm.structureMap)).left).hom ≫ u) (by
        rw [ringedToposCotangentBaseChange_def]
        exact ha)
    refine coneSpecialization_endpoint τ x x' (ι.app X) (ι'.app X') _ _ m _ ?_
    erw [← Category.assoc _ _ (coneSpecialization_compositionIso Fm a.structureMap).choose.hom,
      ← Category.assoc _ _ (coneSpecialization_compositionIso F' a'.structureMap).choose.hom] at ha'
    exact (Iso.eq_inv_comp (τ.app (L.obj K))).mp ha'
  · have eq : U.map n ≫ adj'.counit.app N' = τ.hom.app (H.obj N) ≫
        (ringedToposTotalLeftPullback Bm RB p₂).map (adj.counit.app N) ≫
        ringedToposCotangentBaseChange s s' t p₂ et := by
      unfold n
      rw [ringedToposCotangentDescendedMap_apply]
      exact (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [ringedToposCotangentBaseChange_def] at eq
    refine coneSpecialization_endpoint τ y y' (ι.app Y) (ι'.app Y') _ _ n _ ?_
    erw [Iso.trans_hom (asIso (adj.counit.app N)), Iso.trans_hom (asIso (adj'.counit.app N')),Functor.map_comp,Category.assoc _ _ ((j.app _).hom ≫ v),hb,
      ← Category.assoc (U.map n), eq, Category.assoc (τ.hom.app (H.obj N)),
      Category.assoc ((ringedToposTotalLeftPullback Bm RB p₂).map (adj.counit.app N))]
    rfl
  · unfold r
    rw [ringedToposCotangentDescendedMap_apply]
    exact ((adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)).symm
end HodgeAtoms.Stack

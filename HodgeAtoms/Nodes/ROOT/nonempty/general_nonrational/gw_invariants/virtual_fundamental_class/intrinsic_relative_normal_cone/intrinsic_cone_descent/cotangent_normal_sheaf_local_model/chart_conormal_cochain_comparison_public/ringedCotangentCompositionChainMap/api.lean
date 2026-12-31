module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

theorem existsUnique_pullback_descent_of_isIso_unit
    {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) {X Y : C} {Z : D} (p : F.obj Y ⟶ Z)
    (hp : IsIso p) (hu : IsIso (a.unit.app Y)) (c : F.obj X ⟶ Z) :
    ∃! v : X ⟶ Y, c = F.map v ≫ p := by
  have hn (v : X ⟶ Y) : a.homEquiv X (F.obj Y) (F.map v) = v ≫ a.unit.app Y := by
    rw [Adjunction.homEquiv_unit]
    exact (a.unit.naturality v).symm
  let v := a.homEquiv X (F.obj Y) (c ≫ inv p) ≫ inv (a.unit.app Y)
  have h (f : X ⟶ Y) : c = F.map f ≫ p ↔ f = v := by
    rw [← cancel_mono (inv p), Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      ← (a.homEquiv X (F.obj Y)).injective.eq_iff, hn]
    unfold v
    rw [← cancel_mono (a.unit.app Y), Category.assoc, IsIso.inv_hom_id, Category.comp_id, eq_comm]
  exact ⟨v, (h v).mpr rfl, fun f hf => (h f).mp hf⟩

attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false in
theorem isRingedSquareConormalModel_of_cech
    {CU CP CB CPcech CS CS' : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS] [SmallCategory CS']
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS} {JS' : GrothendieckTopology CS'}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS' AddCommGrpCat.{w}] [JS'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}} {RS' : Sheaf JS' CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fq : Sheaf.RingedToposMorphism RS RS')
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (fdB : Sheaf.RingedToposMorphism RS' RB)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB))
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : SheafOfModules.{w} (ringCatSheaf RU)} (d : M ⟶ G)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{w} ηi) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
  let EU := SheafOfModules.{w} (ringCatSheaf RU)
  let ModB := SheafOfModules.{w} (ringCatSheaf RB)
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
  let βB := fp.structureMap
  let ModBring := SheafOfModules.{w} (ringCatSheaf Bring)
  letI := derivedSheafLocallySmall (ringCatSheaf Bring)
  letI : HasDerivedCategory.{w} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  let baseMap := Sheaf.RingedToposMorphism.squareBaseRingMap.{w} fdP fdB fq fp δ
  let aRing := baseMap.1
  let toPhiB := ringedCotangentBaseRingMap.{w} (αB ≫ βB) fdB.structureMap aRing baseMap.2
  let toX := ringedSquareToExtendedCotangent.{w} fp fdP εP εB ηi cmp
  let gβ := ringedToposMorphismOfRingMap βB
  let Fβ := Sheaf.modulePullback Bring RB gβ
  letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
  let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{w} αB)
  let pullB := Sheaf.modulePullback RU RB εB
  letI : pullB.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RB εB).choose
  let pullLeftB := Sheaf.ringedToposTotalLeftPullback RU RB εB
  let adjB := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RU RB εB).derivedAdj
  let LBcech := ringedToposCotangentComplex.{w} fdB
  let closedBC := ringedToposCotangentBaseChange.{w} ηi fp εP εB (ringedToposIsoSymm cmp)
  let dBmod : pullB.obj M ⟶ pullB.obj G := pullB.map d
  let pullDouble : pullLeftB.obj (DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d))) ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor ModB (-1)).obj (Arrow.mk dBmod)) :=
    (Sheaf.ringedToposPullbackCochainComparison RU RB εB).app
        ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctor_mapComplex pullB (-1)).choose.inv.app (Arrow.mk d))
  let tU := DerivedCategory.TStructure.t (C := EU)
  let tB := DerivedCategory.TStructure.t (C := ModB)
  IsIso aRing → IsIso toPhiB → IsIso toX → IsIso closedBC → IsIso pullDouble →
    IsIso (adjB.unit.app (DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)))) →
    ∀ (pSmooth : X ⟶ (CochainComplex.singleFunctor ModB 0).obj (pullB.obj G))
      (kM : cotangentKernelInQuotientRing.{w} βB ≅ pullB.obj M)
      (eβ : (tB.truncGE (-1)).obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} βB)) ≅
        ((DerivedCategory.singleFunctor ModB 0).obj (cotangentKernelInQuotientRing.{w} βB))⟦(1 : ℤ)⟧)
      (conormalMapB : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} (αB ≫ βB)) ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor ModB (-1)).obj (Arrow.mk dBmod))),
      toX ≫ DerivedCategory.Q.map pSmooth ≫
          (DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (pullB.obj G) =
        pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      isCotangentConormalTruncation.{w} βB eβ →
      closedBC ≫ (tB.truncGEπ (-1)).app _ ≫ eβ.hom ≫
          ((DerivedCategory.singleFunctor ModB 0).map kM.hom)⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors ModB).shiftIso 1 (-1) 0 (by simp)).hom.app (pullB.obj M) =
        pullLeftB.map ((tU.truncGEπ (-1)).app _ ≫ closed.hom ≫
            ((DerivedCategory.singleFunctors EU).shiftIso 1 (-1) 0 (by simp)).hom.app M) ≫
          ringedToposSinglePullbackComparison εB (-1) M →
      isRingedConormalCochainComparison.{w} αB βB dBmod kM pSmooth conormalMapB →
      ∃ cB, isRingedSquareConormalModel fp fq fdP fdB εP εB ηi δ cmp d smooth closed cB := by
  intro EU ModB Bring αB βB ModBring baseMap aRing toPhiB toX gβ Fβ X pullB pullLeftB
    adjB LBcech closedBC dBmod pullDouble tU tB ha hφ hx hbc hd hu pSmooth kM eβ
    conormalMapB hs hβ hc hco
  let cPhiB := inv toPhiB ≫ conormalMapB
  obtain ⟨cB, h, _⟩ := existsUnique_pullback_descent_of_isIso_unit adjB pullDouble hd hu
    (adjB.counit.app LBcech ≫ cPhiB)
  refine ⟨cB, ha, hφ, hx, hbc, hd, hu, pSmooth, kM, eβ, conormalMapB, cPhiB,
    hs, hβ, hc, hco, ?_, h⟩
  exact IsIso.hom_inv_id_assoc toPhiB conormalMapB

end HodgeAtoms.Stack

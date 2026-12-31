module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedToposFactorizationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

section SingleSite

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]


set_option backward.isDefEq.respectTransparency false in
/-- The canonical functorial cochain map from the extended polynomial-resolution
cotangent complex of `α : A ⟶ B` to the polynomial-resolution cotangent complex
of `α ≫ β : A ⟶ C`. -/
def ringedCotangentCompositionChainMap {A B C : Sheaf J CommRingCat.{w}}
    (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α) ⟶
      cotangentCochainComplexOfSheafMap (α ≫ β) := by
  intro g F
  letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  let invId := Sheaf.RingedToposMorphism.inverseImageIdentityComparison J
  let a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A := invId.hom.app A
  have comm : (Sheaf.ringedInverseImage g.geometric).map α ≫ g.structureMap = a ≫ (α ≫ β) := by
    dsimp only [g, ringedToposMorphismOfRingMap, a]
    rw [← Category.assoc, invId.hom.naturality α, Category.assoc]
    rfl
  let adj : F ⊣ Sheaf.moduleDirectImage g :=
    Sheaf.modulePullbackDirectImageAdjunction B C g
  let k := (ringedToposCotangentSimplicialMap_exists α (α ≫ β) g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} α
  let t := cotangentSimplicialModuleOfSheafMap.{w} (α ≫ β)
  let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  exact (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m

set_option backward.isDefEq.respectTransparency false in
/-- On a single ringed site, a morphism in the derived category from the polynomial-resolution
cotangent complex of `α ≫ β` to the two-term conormal complex `[M → G]` is the
cochain-level conormal comparison when it equals the localization of the roof through the
mapping cone `H` of `(p, -u) : X ⟶ G[0] ⊞ Y`, truncated at degree `-1`, where `u` is the
functorial cotangent chain map, `p` is the smooth degree-zero augmentation, and the comparison
from `[M → G]` to `H.truncGE (-1)` sends `G` to the `G[0]` summand in degree `0` and each
kernel section `s` of `β` to the cone-inclusion class of `d(X(s)) - d(X(0))` in degree `-1`. -/
def isRingedConormalCochainComparison {A B C : Sheaf J CommRingCat.{w}}
    (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    {M G : SheafOfModules.{w} (ringCatSheaf C)} (d : M ⟶ G)
    (kM : cotangentKernelInQuotientRing.{w} β ≅ M) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let Y := cotangentCochainComplexOfSheafMap (α ≫ β)
    let K := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf C)) (-1)).obj (Arrow.mk d)
    (X ⟶ (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf C)) 0).obj G) →
    (DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj K) → Prop := by
  intro g F X Y K p conormalMap
  let ModC := SheafOfModules.{w} (ringCatSheaf C)
  letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  let u : X ⟶ Y := ringedCotangentCompositionChainMap α β
  let G0 : CochainComplex ModC ℤ := (CochainComplex.singleFunctor ModC 0).obj G
  let φ : X ⟶ G0 ⊞ Y := biprod.lift p (-u)
  let H : CochainComplex ModC ℤ := CochainComplex.mappingCone φ
  let jY : Y ⟶ H := biprod.inr ≫ CochainComplex.mappingCone.inr φ
  let πH : H ⟶ H.truncGE (-1) := H.πTruncGE (-1)
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map β ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let ηβ := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) ψ).unit.app
    (cotangentKernelInSourceRing.{w} β)
  let adj : F ⊣ Sheaf.moduleDirectImage g :=
    Sheaf.modulePullbackDirectImageAdjunction B C g
  let Lα := cotangentCochainComplexOfSheafMap.{w} α
  let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
  let toUnderlying := eqToIso (private_decl% (Sheaf.moduleDirectImage_comp_underlying g))
  let ηF : Lα.X 0 ⟶ (Sheaf.moduleDirectImage g).obj (X.X 0) := adj.unit.app (Lα.X 0)
  let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  exact IsIso (DerivedCategory.Q.map jY) ∧
    ∃ jS : K ⟶ H.truncGE (-1),
      IsIso (DerivedCategory.Q.map jS) ∧
      (HomologicalComplex.doubleXIso₁ d hrel (by decide)).inv ≫ jS.f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
          (biprod.inl : G0 ⟶ G0 ⊞ Y).f 0 ≫ (CochainComplex.mappingCone.inr φ).f 0 ≫ πH.f 0 ∧
      (∀ (V : D) (s : (cotangentKernelInSourceRing.{w} β).val.obj (op V)),
        let aSec : B.obj.obj (op V) :=
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{w} (F := 𝟭 D) ψ)).val.app (op V) s
        let ξB : (Lα.X 0).val.obj (op V) :=
          e₀.val.app (op V)
            (cotangentSheafGenerator α 0 V (MvPolynomial.X aSec) -
              cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
        let ξC : (X.X 0).val.obj (op V) :=
          (toUnderlying.hom.app (X.X 0)).hom.app (op V) ((flatB.map ηF).hom.app (op V) ξB)
        ((HomologicalComplex.doubleXIso₀ d hrel).inv ≫ jS.f (-1)).val.app (op V)
            (kM.hom.val.app (op V) (ηβ.val.app (op V) s)) =
          ((CochainComplex.mappingCone.inl φ).v 0 (-1) (by omega) ≫ πH.f (-1)).val.app (op V) ξC) ∧
      conormalMap ≫ DerivedCategory.Q.map jS =
        DerivedCategory.Q.map jY ≫ DerivedCategory.Q.map πH


end SingleSite

section ChartModel

attribute [local instance] _root_.Child1


set_option backward.isDefEq.respectTransparency false in

set_option backward.isDefEq.respectTransparency false in
/-- Canonical comparison from the pulled-back descended ambient cotangent complex to
the extended polynomial-resolution complex `X` on `RB`. -/
def ringedSquareToExtendedCotangent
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
    let Fβ := Sheaf.modulePullback Bring RB gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
    let LP := (unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)
    (Sheaf.ringedToposTotalLeftPullback RU RB εB).obj
        ((Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP) ⟶
      DerivedCategory.Q.obj
        ((Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{w} αB)) := by
  intro Bring αB gβ Fβ LP
  letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
  let pGeom : Sheaf.RingedToposMorphism RPcech Bring := ⟨fp.geometric, 𝟙 Bring⟩
  let pFact : Sheaf.RingedToposMorphism.Iso (pGeom.comp gβ) fp := ringedToposFactorizationIso fp
  let hFp := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech RB fp
  letI := hFp.choose
  letI := hFp.choose_spec.2
  let hPg := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech Bring pGeom
  letI := hPg.choose
  letI := hPg.choose_spec.2
  let hGb := Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ
  letI := hGb.choose
  letI := hGb.choose_spec.2
  let hPgGb := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech RB (pGeom.comp gβ)
  letI := hPgGb.choose
  letI := hPgGb.choose_spec.2
  let LPcech := ringedToposCotangentComplex.{w} fdP
  let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RP RPcech εP).derivedAdj
  let Aring := (Sheaf.ringedInverseImage fp.geometric).obj
    ((Sheaf.ringedInverseImage fdP.geometric).obj RS)
  let Lα := cotangentCochainComplexOfSheafMap.{w} αB
  exact (ringedToposDerivedPullbackSquareIso.{w} εP εB ηi fp cmp).hom.app LP ≫
    (Sheaf.ringedToposTotalLeftPullback RPcech RB fp).map (adjP.counit.app LPcech) ≫
    (Sheaf.totalPullbackTwoMorphismComparison pFact).inv.app LPcech ≫
    (Sheaf.totalPullbackCompositionComparison pGeom gβ).hom.app LPcech ≫
    (Sheaf.ringedToposTotalLeftPullback Bring RB gβ).map
      (ringedToposCotangentMap.{w} fdP.structureMap αB pGeom (𝟙 Aring)
        (by rw [Category.comp_id, Category.id_comp])) ≫
    (Sheaf.ringedToposPullbackCochainComparison Bring RB gβ).app Lα

set_option backward.isDefEq.respectTransparency false in
/-- Given the ringed-topos squares of a compatible Čech presentation for an embedding
chart `U ↪ P → S` over a shared smooth base atlas, check that a descended morphism
`cB : R(εB)_*(L_{fdB}) ⟶ Q([M → G])` agrees with the single-site cochain-level
conormal comparison whose smooth augmentation and kernel identification match
`smooth` and `closed`.  The six sites carry the commutative-ring-to-ring sheaf
composition, weak sheafification for abelian-group presheaves, and the locally
bijective weak-sheafification criterion.  On the Čech/base site, `Bring` is the
inverse image of `RPcech`, `αB` and `βB` are the two ring maps, and `X` is the
ordinary module pullback along `βB` of the cotangent cochain complex of `αB`.
The base-ring comparison `aRing` is the morphism of commutative ring sheaves on
the base site given by `squareBaseRingMap` for `δ`; `toPhiB` is the separate
derived cotangent comparison `Q(L_{αB ≫ βB}) → L_{fdB}` induced by `aRing`. -/
def isRingedSquareConormalModel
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
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (cB : (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex.{w} fdB) ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d))) : Prop := by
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
  exact IsIso aRing ∧ IsIso toPhiB ∧ IsIso toX ∧ IsIso closedBC ∧ IsIso pullDouble ∧
    IsIso (adjB.unit.app (DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)))) ∧
    ∃ (pSmooth : X ⟶ (CochainComplex.singleFunctor ModB 0).obj (pullB.obj G))
      (kM : cotangentKernelInQuotientRing.{w} βB ≅ pullB.obj M)
      (eβ : (tB.truncGE (-1)).obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} βB)) ≅
        ((DerivedCategory.singleFunctor ModB 0).obj (cotangentKernelInQuotientRing.{w} βB))⟦(1 : ℤ)⟧)
      (conormalMapB : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} (αB ≫ βB)) ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor ModB (-1)).obj (Arrow.mk dBmod)))
      (cPhiB : LBcech ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor ModB (-1)).obj (Arrow.mk dBmod))),
      toX ≫ DerivedCategory.Q.map pSmooth ≫
          (DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (pullB.obj G) =
        pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G ∧
      isCotangentConormalTruncation.{w} βB eβ ∧
      closedBC ≫ (tB.truncGEπ (-1)).app _ ≫ eβ.hom ≫
          ((DerivedCategory.singleFunctor ModB 0).map kM.hom)⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors ModB).shiftIso 1 (-1) 0 (by simp)).hom.app (pullB.obj M) =
        pullLeftB.map ((tU.truncGEπ (-1)).app _ ≫ closed.hom ≫
            ((DerivedCategory.singleFunctors EU).shiftIso 1 (-1) 0 (by simp)).hom.app M) ≫
          ringedToposSinglePullbackComparison εB (-1) M ∧
      isRingedConormalCochainComparison.{w} αB βB dBmod kM pSmooth conormalMapB ∧
      toPhiB ≫ cPhiB = conormalMapB ∧
      adjB.counit.app LBcech ≫ cPhiB = pullLeftB.map cB ≫ pullDouble


end ChartModel

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_test.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cochain_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cochain_sections
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W




open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
theorem chartSquareSectionTest_of_absolute {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {CB CPcech CS : Type (u+1)} [SmallCategory CB] [SmallCategory CPcech] [SmallCategory CS]
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify JB AddCommGrpCat.{u+1}] [JB.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JPcech AddCommGrpCat.{u+1}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JS AddCommGrpCat.{u+1}] [JS.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {RB : Sheaf JB CommRingCat.{u+1}} {RPcech : Sheaf JPcech CommRingCat.{u+1}}
    {RS : Sheaf JS CommRingCat.{u+1}}
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    [locP : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RB))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism (EtaleRing P) RPcech)
    (εB : Sheaf.RingedToposMorphism (EtaleRing U) RB) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let ηi := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let RU := EtaleRing U
    let RP := EtaleRing P
    let EU := SheafOfModules.{u+1} (ringCatSheaf RU)
    ∀ (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : EU} (d : M ⟶ G)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M),
    let _Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let _αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let LPcech := ringedToposCotangentComplex.{u+1} fdP
    let LP := (unboundedTotalDirectImage εP).obj LPcech
    let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{u+1} RP RPcech εP).derivedAdj
    let _Ω := (sheafDifferentialPair fdP.structureMap).1
    let _a := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique fdP.structureMap).choose
    let _Dp := ringedToposTotalLeftPullback RPcech RB fp
    let _Du := ringedToposTotalLeftPullback RU RB εB
    let _S := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf RB)) 0
    ∀
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      {T : Sheaf (etaleTopology (schemeStack P).toSchPseudofunctor) CommRingCat.{u+1}} (φ : T ⟶ RP) (_hx : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)).IsLE 0)
      (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ⟶ LP)
      (μ : (modulePullback RP RU ηi).obj ((DerivedCategory.homologyFunctor _ 0).obj LP) ⟶ G)
      (baseMap : (ringedInverseImage εP.geometric).obj T ⟶ (ringedInverseImage fdP.geometric).obj RS)
      (hbase : (ringedInverseImage εP.geometric).map φ ≫ εP.structureMap = baseMap ≫ fdP.structureMap),
      (ringedToposTotalLeftPullback RP RPcech εP).map m ≫ adjP.counit.app LPcech =
        ringedToposCotangentMap φ fdP.structureMap εP baseMap hbase →
      isChartSmoothEnd ηi LP G μ smooth →
      let B := (sheafDifferentialPair φ).1
      let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf RP)) 0
      let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app B
      (∀ z : B ⟶ H.obj LP, γ ≫ z = H.map m →
      ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let q := (exists_chartPullbackPoint i W).choose
      (μ.val.app (op Y)).hom (modulePullbackPointValue ηi (H.obj LP) q
        ((z.val.app (op (OpenAt P W))).hom ((sheafDifferentialPair φ).2.d
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.app W x)))))) =
      (d.val.app (op Y)).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
          (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))) →
      ChartSquareSectionTest i fp fdP εP εB cmp d rU smooth := by
  intro hP hU ηi RU RP EU cmp M G d rU Bring αB LPcech LP adjP Ω a Dp Du S
    smooth T φ hx m μ baseMap hbase hm hs B H γ hsection
  refine (chartSquareSectionTest_iff i fp fdP εP εB cmp d rU smooth).mpr ?_
  intro ModB Bring' αB' βB ModBring toX gβ Fβ X pullB pullLeftB a' e he
  let := derivedSheafLocallySmall (ringCatSheaf Bring)
  let locBring : HasDerivedCategory.{u+1} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  refine ChartConormalSectionTest_of_sections i αB' βB εB a'.1 rU d e ?_
  intro t ht
  let adj := modulePullbackDirectImageAdjunction Bring RB gβ
  let Ω' := (sheafDifferentialPair αB).1
  let N := pullB.obj G
  simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app, Category.comp_id] at ht
  with_reducible_and_instances
    have ee := @chartCochain_evaluation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RU RP RB RPcech RS loc locP _ _
      fp fdP εP εB ηi cmp locBring G smooth
    have ee' := ee e he
    have eval := ee'
      ((adj.homEquiv Ω' N).symm t)
  have h := eval (by
    dsimp only [ringedToposSinglePullbackComparison]
    with_reducible_and_instances exact ht)
  obtain ⟨ψ,hsquare,hw⟩ := h
  rw [Equiv.apply_symm_apply] at hw
  let R := Sheaf.moduleDirectImage gβ
  let flatB := SheafOfModules.toSheaf (ringCatSheaf Bring) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
  let flatC := SheafOfModules.toSheaf (ringCatSheaf RB) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
  let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
  let u : flatB.obj (R.obj N) ⟶ flatC.obj N := u₀.hom.app N
  intro w
  with_reducible_and_instances
    have hh := chartProjection_sections i fp fdP εP εB cmp d rU smooth φ hx m μ baseMap hbase hm hs
      hsection ψ (R.obj N) t u hsquare
  with_reducible_and_instances
    have hval := @chartCochain_sections _ _ _ _ Bring RB βB N Ω' t
    have hv := hh (by
      intro V W q y
      with_unfolding_all have hvv := hval W ((sheafDifferentialPair αB).2.d
        (cotangentPulledBackRingSections fp.geometric (𝟙 Bring) q y))
      exact (hw V W q y).trans hvv.symm)
    exact hv
end HodgeAtoms.Stack

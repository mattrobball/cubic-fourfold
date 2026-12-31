module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.liftUnit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalDerived.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.projectionKernel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.siteDouble
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.siteGenerators
import Mathlib.CategoryTheory.Adjunction.Additive
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w u

variable {D : Type (w+1)} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
  [HasSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
open HomologicalComplex CochainComplex CochainComplex.mappingCone
open CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
/-- Compatibility with the closed projection gives simultaneous transport
of an ideal class and its degree zero cochain representative. -/
theorem ringMapSquareSections
    {D' : Type (w+1)} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasSheafify J' AddCommGrpCat.{w+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    {A B C : Sheaf J CommRingCat.{w+1}} {A' B' C' : Sheaf J' CommRingCat.{w+1}}
    (α : A ⟶ B) (β : B ⟶ C) (α' : A' ⟶ B') (β' : B' ⟶ C')
    (v : Sheaf.RingedToposMorphism C C')
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B'))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C'))]
    (b : (ringedInverseImage v.geometric).obj B ⟶ B')
    (hβ : (ringedInverseImage v.geometric).map β ≫ v.structureMap = b ≫ β')
    {M G : SheafOfModules.{w+1} (ringCatSheaf C)}
    {M' G' : SheafOfModules.{w+1} (ringCatSheaf C')} (d : M ⟶ G) (d' : M' ⟶ G')
    (i : cotangentKernelInQuotientRing β ≅ M)
    (i' : cotangentKernelInQuotientRing β' ≅ M')
    (k : (Sheaf.modulePullback C C' v).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    {eβ : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧}
    {eβ' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation β eβ) (he' : isCotangentConormalTruncation β' eβ')
    (hk : ringedToposCotangentMap β β' v b hβ ≫ conormalTruncationMap eβ' ≫
        (DerivedCategory.singleFunctor _ (-1)).map i'.hom =
      (ringedToposTotalLeftPullback C C' v).map (conormalTruncationMap eβ) ≫
        ringedToposSinglePullbackComparison v (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map ((modulePullback C C' v).map i.hom ≫ k.left)) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w+1})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w+1} J).inv.app (ringCatSheaf C)
    letI : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let ηβ := (SheafOfModules.pullbackPushforwardAdjunction.{w+1} (F := 𝟭 D) ψ).unit.app
      (cotangentKernelInSourceRing.{w+1} β)
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B C g
    let Lα := cotangentCochainComplexOfSheafMap.{w+1} α
    let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let toUnderlying := eqToIso ((Sheaf.moduleDirectImage_comp_underlying g))
    let ηF : Lα.X 0 ⟶ (Sheaf.moduleDirectImage g).obj (X.X 0) := adj.unit.app (Lα.X 0)
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose J (forget AddCommGrpCat.{w+1})
    let ξ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :=
          let aSec : B.obj.obj (op V) :=
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{w+1} (F := 𝟭 D) ψ)).val.app (op V) s
          let ξB : (Lα.X 0).val.obj (op V) :=
            e₀.val.app (op V)
              (cotangentSheafGenerator α 0 V (MvPolynomial.X aSec) -
                cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
          let ξC : (X.X 0).val.obj (op V) :=
            (toUnderlying.hom.app (X.X 0)).hom.app (op V) ((flatB.map ηF).hom.app (op V) ξB)
          ξC
    let bSec (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :=
      i.hom.val.app (op V) (ηβ.val.app (op V) s)
    let g' := ringedToposMorphismOfRingMap β'
    let F' := Sheaf.modulePullback B' C' g'
    letI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
    let X' := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α')
    let ψ' := (sheafCompose J' (forget₂ CommRingCat RingCat.{w+1})).map β' ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w+1} J').inv.app (ringCatSheaf C')
    letI : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ'.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ').IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let ηβ' := (SheafOfModules.pullbackPushforwardAdjunction.{w+1} (F := 𝟭 D') ψ').unit.app
      (cotangentKernelInSourceRing.{w+1} β')
    let adj' : F' ⊣ Sheaf.moduleDirectImage g' :=
      Sheaf.modulePullbackDirectImageAdjunction B' C' g'
    let Lα' := cotangentCochainComplexOfSheafMap.{w+1} α'
    let e₀' := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap α')).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let toUnderlying' := eqToIso ((Sheaf.moduleDirectImage_comp_underlying g'))
    let ηF' : Lα'.X 0 ⟶ (Sheaf.moduleDirectImage g').obj (X'.X 0) := adj'.unit.app (Lα'.X 0)
    let flatB' := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w+1})
    let ξ' (V : D') (s : (cotangentKernelInSourceRing β').val.obj (op V)) :=
          let aSec : B'.obj.obj (op V) :=
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{w+1} (F := 𝟭 D') ψ')).val.app (op V) s
          let ξB : (Lα'.X 0).val.obj (op V) :=
            e₀'.val.app (op V)
              (cotangentSheafGenerator α' 0 V (MvPolynomial.X aSec) -
                cotangentSheafGenerator α' 0 V (MvPolynomial.X (0 : B'.obj.obj (op V))))
          let ξC : (X'.X 0).val.obj (op V) :=
            (toUnderlying'.hom.app (X'.X 0)).hom.app (op V) ((flatB'.map ηF').hom.app (op V) ξB)
          ξC
    let b' (V : D') (s : (cotangentKernelInSourceRing β').val.obj (op V)) :=
      i'.hom.val.app (op V) (ηβ'.val.app (op V) s)
    let W := Sheaf.modulePullback C C' v
  letI : W.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
    let P := W.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (x : P.obj X ⟶ X'),
    (let L' := cotangentCochainComplexOfSheafMap α'
    let e := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let e' := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α')).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    ∀ {V : D} {U : D'} (q : (v.geometric.L.obj
      ((presheafToSheaf J (Type (w+1))).obj (yoneda.obj V))).obj.obj (op U))
      (z : B.obj.obj (op V)),
    let m := e.val.app (op V) (cotangentSheafGenerator α 0 V (MvPolynomial.X z) -
        cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
    let m' := e'.val.app (op U) (cotangentSheafGenerator α' 0 U
        (MvPolynomial.X (cotangentPulledBackRingSections v.geometric b q z)) -
        cotangentSheafGenerator α' 0 U (MvPolynomial.X (0 : B'.obj.obj (op U))))
    ((x.f 0).val.app (op U)).hom (modulePullbackPointValue v (X.X 0) q
       ((modulePullbackUnitOnTypes g (Lα.X 0)).hom.app (op V) m)) =
       (modulePullbackUnitOnTypes g' (L'.X 0)).hom.app (op U) m' ) →
    ∀ (V : D) (U : D')
        (q : (v.geometric.L.obj ((presheafToSheaf J (Type (w+1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing β).val.obj (op V)),
      ∃ s', k.left.val.app (op U) (modulePullbackPointValue v M q (bSec V s)) = b' U s' ∧
        (x.f 0).val.app (op U) (modulePullbackPointValue v (X.X 0) q (ξ V s)) = ξ' U s' := by
  intro g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X ψ
  let : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ adj Lα e₀ toUnderlying ηF flatB ξ bSec g' F'
  let : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
  intro X' ψ'
  let : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ'.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ').IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ' adj' Lα' e₀' toUnderlying' ηF' flatB' ξ' b' W
  let : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
  intro P x xh
  have kh := fun {V : D} {U : D'} => conormalProjection_kernelSections β β' v b hβ he he' i i' k.left hk (V := V) (U := U)
  intro V U q s
  refine (kh (V := V) (U := U) q s).elim fun s' hss => ?_
  have hs := hss.1
  have hclass := hss.2
  have hx := xh (V := V) (U := U) q (cotangentKernelSectionValue β s)
  dsimp only at hx
  rw [← hs] at hx
  refine ⟨s', ?_, ?_⟩
  · exact hclass
  · have h₁ := cotangentLift_unit α β V s
    have h₂ := cotangentLift_unit α' β' U s'
    let eval := fun z => ((x.f 0).val.app (op U)).hom (modulePullbackPointValue v (X.X 0) q z)
    have E := congrArg eval h₁
    have H := hx.trans h₂.symm
    with_reducible have hz := E.trans H
    with_reducible exact hz
end HodgeAtoms.Stack.CotangentLocal

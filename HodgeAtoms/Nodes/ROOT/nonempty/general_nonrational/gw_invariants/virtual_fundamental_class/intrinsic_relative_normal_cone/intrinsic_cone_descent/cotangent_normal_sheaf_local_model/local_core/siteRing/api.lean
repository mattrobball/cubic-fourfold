module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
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
  [HasWeakSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
open HomologicalComplex CochainComplex CochainComplex.mappingCone
/-- Comparison of the full conormal maps after change of ringed site.
Compatibility with the two arrows of the cone and with the lifted
generators at generalized points suffices. -/
theorem isRingedConormalCochainComparison_siteChange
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
    {M G : SheafOfModules.{w+1} (ringCatSheaf C)}
    {M' G' : SheafOfModules.{w+1} (ringCatSheaf C')} (d : M ⟶ G) (d' : M' ⟶ G')
    (i : cotangentKernelInQuotientRing β ≅ M)
    (i' : cotangentKernelInQuotientRing β' ≅ M')
    (k : (Sheaf.modulePullback C C' v).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d') :
    let Z := SheafOfModules.{w+1} (ringCatSheaf C)
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let Y := cotangentCochainComplexOfSheafMap (α ≫ β)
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
    let b (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :=
      i.hom.val.app (op V) (ηβ.val.app (op V) s)
    let g' := ringedToposMorphismOfRingMap β'
    let F' := Sheaf.modulePullback B' C' g'
    letI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
    let X' := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α')
    let Y' := cotangentCochainComplexOfSheafMap (α' ≫ β')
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

    let Z' := SheafOfModules.{w+1} (ringCatSheaf C')
    let S := CochainComplex.singleFunctor Z 0
    let S' := CochainComplex.singleFunctor Z' 0
    let T := cochainDoubleFunctor Z (-1)
    let T' := cochainDoubleFunctor Z' (-1)
    let W := Sheaf.modulePullback C C' v
    letI : W.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
    let P := W.mapHomologicalComplex (ComplexShape.up ℤ)
    let τ := Sheaf.ringedToposPullbackCochainComparison C C' v
    let L := Sheaf.ringedToposTotalLeftPullback C C' v
    ∀ (p : X ⟶ S.obj G) (p' : X' ⟶ S'.obj G')
      (c : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj (T.obj (Arrow.mk d)))
      (c' : DerivedCategory.Q.obj Y' ⟶ DerivedCategory.Q.obj (T'.obj (Arrow.mk d'))),
    isRingedConormalCochainComparison α β d i p c →
    isRingedConormalCochainComparison α' β' d' i' p' c' →
    ∀ (x : P.obj X ⟶ X') (y : P.obj Y ⟶ Y') (z : P.obj (S.obj G) ⟶ S'.obj G'),
    P.map p ≫ z = x ≫ p' →
    P.map (ringedCotangentCompositionChainMap α β) ≫ y = x ≫ ringedCotangentCompositionChainMap α' β' →
    W.map (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫ z.f 0 =
      k.right ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G').inv →
    (∀ (V : D) (U : D')
        (q : (v.geometric.L.obj ((presheafToSheaf J (Type (w+1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing β).val.obj (op V)),
      ∃ s', k.left.val.app (op U) (modulePullbackPointValue v M q (b V s)) = b' U s' ∧
        (x.f 0).val.app (op U) (modulePullbackPointValue v (X.X 0) q (ξ V s)) = ξ' U s') →
    L.map c ≫ τ.app _ ≫ DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ T'.map k) = τ.app Y ≫ DerivedCategory.Q.map y ≫ c' := by
  intro Z g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X Y ψ
  let : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ adj Lα e₀ toUnderlying ηF flatB ξ b g' F'
  let : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
  intro X' Y' ψ'
  let : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ'.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D') ψ').IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ' adj' Lα' e₀' toUnderlying' ηF' flatB' ξ' b' Z' S S' T T' W
  let : W.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
  intro P τ L p p' c c' hc hc' x y z hp hu hz hb
  delta isRingedConormalCochainComparison at hc hc'
  obtain ⟨_, j, _, hj₀, hj, he⟩ := hc
  obtain ⟨_, j', hi, hj₀', hj', he'⟩ := hc'
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let f := biprod.lift p (-ringedCotangentCompositionChainMap α β)
  let f' := biprod.lift p' (-ringedCotangentCompositionChainMap α' β')
  have hgen := conormalCone_siteGenerators β β' v i i' k.left (x.f 0)
    ((doubleXIso₀ d h).inv ≫ j.f (-1)) ((doubleXIso₀ d' h).inv ≫ j'.f (-1))
    ((inl f).v 0 (-1) rfl ≫ ((mappingCone f).πTruncGE (-1)).f (-1))
    ((inl f').v 0 (-1) rfl ≫ ((mappingCone f').πTruncGE (-1)).f (-1))
    ξ ξ'
  with_reducible have hg := hgen hj hj' hb
  have : (Sheaf.moduleDirectImage v).Additive :=
    (Sheaf.modulePullbackDirectImageAdjunction C C' v).right_adjoint_additive
  exact conormalCone_siteDouble (Sheaf.modulePullbackDirectImageAdjunction C C' v)
    DerivedCategory.Q DerivedCategory.Q L τ d d' k p (-ringedCotangentCompositionChainMap α β)
    p' (-ringedCotangentCompositionChainMap α' β') x y z hp
    (by rw [P.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hu]) hz j j' c c' hi he he' hj₀ hj₀' hg

end HodgeAtoms.Stack.CotangentLocal

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.exact_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothDegreeZero

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack.CotangentLocal

universe u
set_option backward.isDefEq.respectTransparency false

open TauCeti.SheafOfModules (ringCatSheaf)
/-- The chosen exact pullback comparison on degree zero is computed on a
normalized smooth projection by pulling the projection back. -/
theorem smoothDegreeZero_exact
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback R S φ))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback R S φ))
    (K₀ : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R)))
    (d : K₀ ⟶ (DerivedCategory.singleFunctor _ 0).obj ((DerivedCategory.homologyFunctor _ 0).obj K₀))
    (hd : (DerivedCategory.homologyFunctor _ 0).map d ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _) :
    letI := hLim
    letI := hColim
    let F := Sheaf.modulePullback R S φ
    let LF := Sheaf.ringedToposTotalLeftPullback R S φ
    let C₀ := DerivedCategory.Q.objPreimage K₀
    let k₀ := DerivedCategory.Q.objObjPreimageIso K₀
    let h₀ := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec C₀ 0
    let θK : (DerivedCategory.homologyFunctor _ 0).obj (LF.obj K₀) ≅
        F.obj ((DerivedCategory.homologyFunctor _ 0).obj K₀) :=
      ((DerivedCategory.homologyFunctor _ 0).mapIso (LF.mapIso k₀)).symm ≪≫ h₀.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C₀).symm ≪≫
          (DerivedCategory.homologyFunctor _ 0).mapIso k₀)
    (DerivedCategory.homologyFunctor _ 0).map (LF.map d ≫ ringedToposSinglePullbackComparison φ 0 _) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = θK.hom := by
  intro F LF C₀ k₀ h₀ θK
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let : PreservesFiniteLimits F := hLim
  let : PreservesFiniteColimits F := hColim
  let : F.Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let : Functor.HasLeftDerivedFunctor
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let LF₀ := Functor.totalLeftDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh W
  let lift : F.mapDerivedCategory ⟶ LF₀ :=
    Functor.leftDerivedLift LF₀ (Functor.totalLeftDerivedCounit _ _ _) W
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh.hom
  have : IsIso lift := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose
  have H := smoothDegreeZero_homology F LF lift
    (fun M => ((Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec M 0).choose)
    (fun M => by
      rw [((Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec M 0).choose_spec]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rfl)
    (Sheaf.ringedToposPullbackCochainComparison R S φ)
    (fun X => by
      rw [IsIso.eq_inv_comp, Sheaf.ringedToposPullbackCochainComparison_app]
      exact exactFunctor_leftDerivedLift_counit F X) K₀ d hd
  rw [ringedToposSinglePullbackComparison_eq_comp R S φ]
  rw [derivedSingleCochainComparison_eq_public] at H
  exact H
end HodgeAtoms.Stack.CotangentLocal

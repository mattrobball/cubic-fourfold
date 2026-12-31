module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.pullback_monoidal_flat_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitCompDiagram

public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R₀ : Sheaf J CommRingCat.{w}) (R₁ : Sheaf K CommRingCat.{w})
  (φ : Sheaf.RingedToposMorphism R₀ R₁)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]

/-- The single-complex comparison of the total left pullback, in terms of the comparison on
cochain complexes. -/
theorem ringedToposSinglePullbackComparison_eq_comp (n : ℤ)
    (M : SheafOfModules.{w} (ringCatSheaf R₀)) :
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    ringedToposSinglePullbackComparison φ n M =
      (Sheaf.ringedToposPullbackCochainComparison R₀ R₁ φ).app
          ((CochainComplex.singleFunctor _ n).obj M) ≫
        DerivedCategory.Q.map ((singleMapHomologicalComplex (Sheaf.modulePullback R₀ R₁ φ)
          (ComplexShape.up ℤ) n).hom.app M) := by
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  dsimp only [ringedToposSinglePullbackComparison]
  exact HodgeAtoms.derivedSingleCochainComparison_eq_public _ _ _ n M

/-- The unit comparison of flat-term K-flat complexes is inverse to the degree-zero single
comparison followed by the unit comparison of the module pullback. -/
theorem flatKFlatCochainPullbackEpsilon_hom_comp_single :
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
    (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom ≫
        (singleMapHomologicalComplex (Sheaf.modulePullback R₀ R₁ φ)
          (ComplexShape.up ℤ) 0).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R₀))) ≫
        (single _ (ComplexShape.up ℤ) 0).map
          (Functor.OplaxMonoidal.η (Sheaf.modulePullback R₀ R₁ φ)) = 𝟙 _ := by
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
  refine HodgeAtoms.NativeZariskiLiftAssembly.cochainSingleCancel
    (Sheaf.modulePullback R₀ R₁ φ) _ _
    (Functor.LaxMonoidal.ε (Sheaf.modulePullback R₀ R₁ φ)) _ (Functor.Monoidal.ε_η _) _ ?_
  have h := Sheaf.flatKFlatCochainPullbackEpsilon_hom R₀ R₁ φ
  refine (congrArg (fun v => (singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) _).inv ≫
    HomologicalComplex.Hom.f v 0) h).trans ?_
  rw [mkHomFromSingle_f, Iso.inv_hom_id_assoc]

/-- The unit comparison of the total left pullback, read through the localization
identifications of the two derived tensor units, is the single-complex comparison followed by
the unit comparison of the module pullback. -/
theorem totalLeftPullback_η_single :
    letI := derived_monoidal_structure R₀
    letI := derived_monoidal_structure R₁
    letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
    letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
    (Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ).map
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R₀))).app
          (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₀)) (ComplexShape.up ℤ))).inv ≫
      Functor.OplaxMonoidal.η (Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ) ≫
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R₁))).app
          (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))).hom =
    ringedToposSinglePullbackComparison φ 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R₀))) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0).map
        (Functor.OplaxMonoidal.η (Sheaf.modulePullback R₀ R₁ φ)) := by
  letI := derived_monoidal_structure R₀
  letI := derived_monoidal_structure R₁
  letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
  have h := Sheaf.totalLeftPullback_η_unitIso R₀ R₁ φ
  haveI := Sheaf.flatKFlatCochainPullbackEpsilon_hom_isIso R₀ R₁ φ
  have hinv := IsIso.inv_eq_of_hom_inv_id
    (flatKFlatCochainPullbackEpsilon_hom_comp_single R₀ R₁ φ)
  have hs := ringedToposSinglePullbackComparison_eq_comp R₀ R₁ φ 0
    (𝟙_ (SheafOfModules.{w} (ringCatSheaf R₀)))
  have hη := DerivedCategory.Q_map_single_map _ 0
    (Functor.OplaxMonoidal.η (Sheaf.modulePullback R₀ R₁ φ))
  dsimp only at h
  rw [← Category.assoc]
  refine (congrArg (fun k => k ≫ ((DerivedCategory.quotientCompQhIso
    (SheafOfModules.{w} (ringCatSheaf R₁))).app
      (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))).hom) h.symm).trans ?_
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hinv, hs, ← hη,
    Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack

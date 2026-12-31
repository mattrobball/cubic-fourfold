module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.pullback_monoidal_flat_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatTensorComposite
public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "ringCatSheaf" => TauCeti.SheafOfModules.ringCatSheaf
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
attribute [local instance] schemeDerivedMonoidal
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive TauCeti.SheafOfModules.monoidalCategory


attribute [local irreducible] nativeZariskiModuleLift zariskiLiftedRingedToposMorphism
  CategoryTheory.Sheaf.modulePullback ringedToposTotalLeftPullback
  zariskiHasDerivedCategory zariskiLiftedCommRingSheaf
  derived_symmetric_monoidal_tensor derived_monoidal_structure

/-- Compute the tensor comparison of native lift followed by ringed topos
pullback on a pair of flat-term K-flat representatives. -/
theorem nativeZariskiDerivedLift_beforePullback_tensor
    {C T : Scheme.{0}} (g : C ⟶ T)
    (mT : NativeZariskiLiftMonoidal T)
    (hT : IsCanonicalNativeZariskiLiftMonoidal T mT)
    (K M : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory) :
  let P := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)
  letI := mT
  let φ := zariskiLiftedRingedToposMorphism.{0,1} g
  let RT := (zariskiLiftedCommRingSheaf.{0,1} T).1
  let RC := (zariskiLiftedCommRingSheaf.{0,1} C).1
  letI : P.Braided := pullback_symmetric_monoidal _ _ φ
  letI := (nativeZariskiModuleLift_exact T).1
  letI := (nativeZariskiModuleLift_exact T).2.1
  letI := (nativeZariskiModuleLift_exact T).2.2
  letI : (modulePullback _ _ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let FT := (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)
  let b := ringedToposPullbackCochainComparison RT RC φ
  let e := (nativeZariskiModuleLift T).mapDerivedCategoryFactors
  let st := (isCanonicalNativeZariskiLiftTensor_iff T mT).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff T mT).mp hT).2)
  let ht := st.choose
  let tμ := st.choose_spec.1 K.obj M.obj K.property M.property
  let μT := tμ.choose
  let KM := HomologicalComplex.tensorObj (C := T.Modules) K.obj M.obj
  let k := FT.obj K.obj
  let l := FT.obj M.obj
  let kl := HomologicalComplex.tensorObj k l
  let hk := ht _ K.property
  let hl := ht _ M.property

  let V := (modulePullback RT RC φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let hVk := ((flatKFlatCochainPullback RT RC φ).obj ⟨k,hk⟩).property
  let hVl := ((flatKFlatCochainPullback RT RC φ).obj ⟨l,hl⟩).property
  let klμ : HomologicalComplex.tensorObj (V.obj k) (V.obj l) ⟶ V.obj kl :=
    (flatKFlatCochainPullbackMu RT RC φ ⟨k,hk⟩ ⟨l,hl⟩).hom
  let s := (schemeDerivedFlatTensorIso T K.obj M.obj K.property M.property).hom
  let r := (ringedSiteDerivedFlatTensorIso RC (V.obj k) (V.obj l) hVk hVl).hom ≫ DerivedCategory.Q.map klμ
  let m' := DerivedCategory.Q.map (V.map μT)
  let fa (X : CochainComplex T.Modules ℤ) := P.map (e.hom.app X) ≫ b.app (FT.obj X)
  let A := nativeZariskiDerivedLift T ⋙ P
  Functor.LaxMonoidal.μ A (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
    A.map s ≫ fa KM = (fa K.obj ⊗ₘ fa M.obj) ≫ r ≫ m' := by
  intro P φ RT RC FT b e st ht tμ μT KM k l kl hk hl V hVk hVl klμ s r m' fa A
  let := mT
  let : P.Braided := pullback_symmetric_monoidal _ _ φ
  let := (nativeZariskiModuleLift_exact T).1
  let := (nativeZariskiModuleLift_exact T).2.1
  let := (nativeZariskiModuleLift_exact T).2.2
  let : (modulePullback _ _ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have hμT := tμ.choose_spec.2
  have hG := totalLeftPullback_μ_flatTensorIso RT RC φ k l hk hl
  have hm := b.naturality μT
  exact flatTensorComposite_lax (nativeZariskiDerivedLift T) P s
    (e.hom.app K.obj) (e.hom.app M.obj) (e.hom.app KM)
    (ringedSiteDerivedFlatTensorIso RT k l hk hl).hom (DerivedCategory.Q.map μT)
    (b.app k) (b.app l) (b.app (FT.obj KM)) (b.app kl) r m' hμT hG hm
end HodgeAtoms

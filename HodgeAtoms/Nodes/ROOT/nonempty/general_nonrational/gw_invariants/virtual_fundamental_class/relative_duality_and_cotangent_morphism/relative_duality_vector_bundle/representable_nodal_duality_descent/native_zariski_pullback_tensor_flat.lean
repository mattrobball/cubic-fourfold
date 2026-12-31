module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.pullback_monoidal_flat_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatTensorSquare_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatTensorComposite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiDerivedPullbackComparison_app_Q_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiDerivedLift_afterPullback_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiDerivedLift_beforePullback_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLift_pullback_tensor_localized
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

@[blueprint "native_zariski_pullback_tensor_flat"]
theorem nativeZariskiDerivedPullbackComparison_tensor_flat
    {C T : Scheme.{0}} (g : C ⟶ T)
    (mC : NativeZariskiLiftMonoidal C) (mT : NativeZariskiLiftMonoidal T)
    (hC : IsCanonicalNativeZariskiLiftMonoidal C mC)
    (hT : IsCanonicalNativeZariskiLiftMonoidal T mT)
    (hs : schemeDerivedPullbackIsStrong g) :
    letI := mC
    letI := mT
    let P := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)
    letI : P.Braided := pullback_symmetric_monoidal _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)
    let Z := LZ[g]
    letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
    letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
    let A := nativeZariskiDerivedLift T ⋙ P
    let B := Z ⋙ nativeZariskiDerivedLift C
    let θ := nativeZariskiDerivedPullbackComparison g
    ∀ K M : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory,
      let X := DerivedCategory.Q.obj K.obj
      let Y := DerivedCategory.Q.obj M.obj
      Functor.LaxMonoidal.μ A X Y ≫ θ.app (X ⊗ Y) =
        (θ.app X ⊗ₘ θ.app Y) ≫ Functor.LaxMonoidal.μ B X Y := by
  classical
  refine fun K M => ?_
  let P := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)
  let Z := LZ[g]
  let θ := nativeZariskiDerivedPullbackComparison g
  let := mC
  let := mT
  let φ := zariskiLiftedRingedToposMorphism.{0,1} g
  let RT := (zariskiLiftedCommRingSheaf.{0,1} T).1
  let RC := (zariskiLiftedCommRingSheaf.{0,1} C).1
  let : P.Braided := pullback_symmetric_monoidal _ _ φ
  let : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
  let : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
  let : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
  let : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
  let := (nativeZariskiModuleLift_exact T).1
  let := (nativeZariskiModuleLift_exact T).2.1
  let := (nativeZariskiModuleLift_exact T).2.2
  let := (nativeZariskiModuleLift_exact C).1
  let := (nativeZariskiModuleLift_exact C).2.1
  let := (nativeZariskiModuleLift_exact C).2.2
  let : (modulePullback _ _ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let CT := (SchemeFlatCochain.sourceData T.sheaf).flatKFlat
  let CC := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
  let : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf T.sheaf)) ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
  let : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) := (SchemeFlatCochain.sourceData C.sheaf).monoidal
  let : CT.IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  let : CC.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  let U := (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let : (U ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let a := (U ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q
    (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ))
  let spec := (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G := CC.lift (CT.ι ⋙ U) spec.choose
  let : G.OplaxMonoidal := spec.choose_spec.choose

  let FT := (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)
  let FC := (nativeZariskiModuleLift C).mapHomologicalComplex (ComplexShape.up ℤ)
  let t := NatTrans.mapHomologicalComplex (nativeZariskiLift_pullback g) (ComplexShape.up ℤ)
  let b := ringedToposPullbackCochainComparison RT RC φ
  let e := (nativeZariskiModuleLift T).mapDerivedCategoryFactors
  let j := (nativeZariskiModuleLift C).mapDerivedCategoryFactors
  have st := (isCanonicalNativeZariskiLiftTensor_iff T mT).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff T mT).mp hT).2)
  have sc := (isCanonicalNativeZariskiLiftTensor_iff C mC).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff C mC).mp hC).2)
  let ht := st.choose
  let hc := sc.choose
  have tμ := st.choose_spec.1 K.obj M.obj K.property M.property
  have cμ := sc.choose_spec.1 (U.obj K.obj) (U.obj M.obj) (spec.choose K) (spec.choose M)
  let μT := tμ.choose
  let μC := cμ.choose
  let KM := HomologicalComplex.tensorObj (C := T.Modules) K.obj M.obj
  let UKM := HomologicalComplex.tensorObj (C := C.Modules) (U.obj K.obj) (U.obj M.obj)
  let k := FT.obj K.obj
  let l := FT.obj M.obj
  let kl := HomologicalComplex.tensorObj k l
  let hk := ht _ K.property
  let hl := ht _ M.property

  let V := (modulePullback RT RC φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let hVk := ((flatKFlatCochainPullback RT RC φ).obj ⟨k,hk⟩).property
  let hVl := ((flatKFlatCochainPullback RT RC φ).obj ⟨l,hl⟩).property
  let δ : U.obj KM ⟶ UKM := (Functor.OplaxMonoidal.δ G K M).hom
  let klμ : HomologicalComplex.tensorObj (V.obj k) (V.obj l) ⟶ V.obj kl :=
    (flatKFlatCochainPullbackMu RT RC φ ⟨k,hk⟩ ⟨l,hl⟩).hom
  let τ (W : CochainComplex T.Modules ℤ) : V.obj (FT.obj W) ⟶ FC.obj (U.obj W) := t.app W
  have hθ := nativeZariskiDerivedPullbackComparison_app_Q_hom g
  let s := (schemeDerivedFlatTensorIso T K.obj M.obj K.property M.property).hom
  let r := (ringedSiteDerivedFlatTensorIso RC (V.obj k) (V.obj l) hVk hVl).hom ≫ DerivedCategory.Q.map klμ
  let p := (ringedSiteDerivedFlatTensorIso RC (FC.obj (U.obj K.obj)) (FC.obj (U.obj M.obj))
    (hc _ (spec.choose K)) (hc _ (spec.choose M))).hom ≫ DerivedCategory.Q.map μC
  let m' := DerivedCategory.Q.map (V.map μT)
  let n' := DerivedCategory.Q.map (FC.map δ)
  let α := DerivedCategory.Q.map (τ K.obj)
  let β := DerivedCategory.Q.map (τ M.obj)
  let γ := DerivedCategory.Q.map (τ KM)
  have left := nativeZariskiDerivedLift_beforePullback_tensor g mT hT K M
  have right := nativeZariskiDerivedLift_afterPullback_tensor g mC hC hs K M
  let fa (X : CochainComplex T.Modules ℤ) := P.map (e.hom.app X) ≫ b.app (FT.obj X)
  let gd (X : CochainComplex T.Modules ℤ) := (nativeZariskiDerivedLift C).map (a.app X) ≫
    j.hom.app (U.obj X)
  have hlast := nativeZariskiLift_pullback_tensor_localized g mC mT hC hT K M
  have hcomp (X : CochainComplex T.Modules ℤ) :
      θ.app (DerivedCategory.Q.obj X) ≫ gd X = fa X ≫ DerivedCategory.Q.map (τ X) :=
    (hθ X).trans (Category.assoc (P.map (e.hom.app X)) (b.app (FT.obj X))
      (DerivedCategory.Q.map (τ X))).symm
  have paste := flatTensorComposite_intertwine (nativeZariskiDerivedLift T ⋙ P)
    (Z ⋙ nativeZariskiDerivedLift C) θ s (fa K.obj) (fa M.obj) (fa KM)
    (gd K.obj) (gd M.obj) (gd KM) (r ≫ m') n' p α β γ
  refine paste ?_ ?_ ?_ ?_ ?_ ?_
  · exact left
  · set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact right
  · exact hcomp K.obj
  · exact hcomp M.obj
  · exact hcomp KM
  · exact hlast
end HodgeAtoms

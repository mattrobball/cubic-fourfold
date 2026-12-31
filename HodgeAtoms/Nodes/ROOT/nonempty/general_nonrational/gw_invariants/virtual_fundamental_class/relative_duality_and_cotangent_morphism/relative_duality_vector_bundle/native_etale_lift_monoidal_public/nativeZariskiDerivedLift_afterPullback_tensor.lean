module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullback_thenLax_tensor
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

/-- Tensor comparison for the composite that pulls back first, including
invertibility of the target change of representatives. -/
theorem nativeZariskiDerivedLift_afterPullback_tensor
    {C T : Scheme.{0}} (g : C ⟶ T)
    (mC : NativeZariskiLiftMonoidal C)
    (hC : IsCanonicalNativeZariskiLiftMonoidal C mC)
    (hs : schemeDerivedPullbackIsStrong g)
    (K M : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory) :
  let Z := LZ[g]
  letI := mC
  let RC := (zariskiLiftedCommRingSheaf.{0,1} C).1
  letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
  letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
  letI := (nativeZariskiModuleLift_exact C).1
  letI := (nativeZariskiModuleLift_exact C).2.1
  letI := (nativeZariskiModuleLift_exact C).2.2
  let CT := (SchemeFlatCochain.sourceData T.sheaf).flatKFlat
  let CC := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf T.sheaf)) ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) := (SchemeFlatCochain.sourceData C.sheaf).monoidal
  letI : CT.IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : CC.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  let U := (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  letI : (U ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let a := (U ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q
    (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ))
  let spec := (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G := CC.lift (CT.ι ⋙ U) spec.choose
  letI : G.OplaxMonoidal := spec.choose_spec.choose
  let FC := (nativeZariskiModuleLift C).mapHomologicalComplex (ComplexShape.up ℤ)
  let j := (nativeZariskiModuleLift C).mapDerivedCategoryFactors
  let sc := (isCanonicalNativeZariskiLiftTensor_iff C mC).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff C mC).mp hC).2)
  let hc := sc.choose
  let cμ := sc.choose_spec.1 (U.obj K.obj) (U.obj M.obj) (spec.choose K) (spec.choose M)
  let μC := cμ.choose
  let KM := HomologicalComplex.tensorObj (C := T.Modules) K.obj M.obj
  let UKM := HomologicalComplex.tensorObj (C := C.Modules) (U.obj K.obj) (U.obj M.obj)
  let δ : U.obj KM ⟶ UKM := (Functor.OplaxMonoidal.δ G K M).hom
  let s := (schemeDerivedFlatTensorIso T K.obj M.obj K.property M.property).hom
  let p := (ringedSiteDerivedFlatTensorIso RC (FC.obj (U.obj K.obj)) (FC.obj (U.obj M.obj))
    (hc _ (spec.choose K)) (hc _ (spec.choose M))).hom ≫ DerivedCategory.Q.map μC
  let n' := DerivedCategory.Q.map (FC.map δ)
  let B := Z ⋙ nativeZariskiDerivedLift C
  let gd (X : CochainComplex T.Modules ℤ) := (nativeZariskiDerivedLift C).map (a.app X) ≫
    j.hom.app (U.obj X)
  (Functor.LaxMonoidal.μ B (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
    B.map s ≫ gd KM ≫ n' = (gd K.obj ⊗ₘ gd M.obj) ≫ p) ∧
  IsIso (B.map s ≫ gd KM ≫ n') := by
  intro Z RC CT CC U a spec G FC j sc hc cμ μC KM UKM δ s p n' B gd
  let := mC
  have hμC := cμ.choose_spec.2
  have right := schemeDerivedPullback_thenLax_tensor g hs (nativeZariskiDerivedLift C)
    (FC ⋙ DerivedCategory.Q) j K M p hμC
  exact right
end HodgeAtoms

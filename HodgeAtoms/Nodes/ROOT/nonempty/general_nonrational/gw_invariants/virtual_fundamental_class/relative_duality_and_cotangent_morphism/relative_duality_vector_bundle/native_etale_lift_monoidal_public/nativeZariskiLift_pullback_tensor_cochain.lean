module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLift_pullback_tensor_of_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.cochainTensorComparisonSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatKFlatCochainPullbackMu_ιTensorObj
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
  CategoryTheory.Sheaf.modulePullback zariskiLiftedCommRingSheaf
attribute [local instance] Scheme.Modules.instMonoidalCategory
set_option cleanup.letToHave false
/-- On flat complexes the ordinary pullback comparison respects the lift tensor
maps, with the scheme pullback map in the oplax direction. -/
theorem nativeZariskiLift_pullback_tensor_cochain
    {C T : Scheme.{0}} (g : C ⟶ T)
    (mC : NativeZariskiLiftMonoidal C) (mT : NativeZariskiLiftMonoidal T)
    (hC : IsCanonicalNativeZariskiLiftMonoidal C mC)
    (hT : IsCanonicalNativeZariskiLiftMonoidal T mT)
    (K M : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory) :
  let φ := zariskiLiftedRingedToposMorphism.{0,1} g
  let RT := (zariskiLiftedCommRingSheaf.{0,1} T).1
  let RC := (zariskiLiftedCommRingSheaf.{0,1} C).1
  letI := (nativeZariskiModuleLift_exact T).1
  letI := (nativeZariskiModuleLift_exact T).2.1
  letI := (nativeZariskiModuleLift_exact T).2.2
  letI := (nativeZariskiModuleLift_exact C).1
  letI := (nativeZariskiModuleLift_exact C).2.1
  letI := (nativeZariskiModuleLift_exact C).2.2
  letI : (modulePullback _ _ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let CT := (SchemeFlatCochain.sourceData T.sheaf).flatKFlat
  let CC := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf T.sheaf)) ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) := (SchemeFlatCochain.sourceData C.sheaf).monoidal
  letI : CT.IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : CC.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  let U := (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let spec := (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G := CC.lift (CT.ι ⋙ U) spec.choose
  letI : G.OplaxMonoidal := spec.choose_spec.choose

  let FT := (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)
  let FC := (nativeZariskiModuleLift C).mapHomologicalComplex (ComplexShape.up ℤ)
  let t := NatTrans.mapHomologicalComplex (nativeZariskiLift_pullback g) (ComplexShape.up ℤ)
  let st := (isCanonicalNativeZariskiLiftTensor_iff T mT).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff T mT).mp hT).2)
  let sc := (isCanonicalNativeZariskiLiftTensor_iff C mC).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff C mC).mp hC).2)
  let ht := st.choose
  let tμ := st.choose_spec.1 K.obj M.obj K.property M.property
  let cμ := sc.choose_spec.1 (U.obj K.obj) (U.obj M.obj) (spec.choose K) (spec.choose M)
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
  let δ : U.obj KM ⟶ UKM := (Functor.OplaxMonoidal.δ G K M).hom
  let klμ : HomologicalComplex.tensorObj (V.obj k) (V.obj l) ⟶ V.obj kl :=
    (flatKFlatCochainPullbackMu RT RC φ ⟨k,hk⟩ ⟨l,hl⟩).hom
  let τ (W : CochainComplex T.Modules ℤ) : V.obj (FT.obj W) ⟶ FC.obj (U.obj W) := t.app W
  klμ ≫ V.map μT ≫ τ KM ≫ FC.map δ =
    HomologicalComplex.tensorHom (τ K.obj) (τ M.obj) ≫ μC := by
  intro φ RT RC CT CC U spec G FT FC t st sc ht tμ cμ μT μC KM UKM k l kl hk hl V δ klμ τ
  let := (nativeZariskiModuleLift_exact T).1
  let := (nativeZariskiModuleLift_exact C).1
  let : (modulePullback _ _ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let := modulePullbackMonoidal RT RC φ
  let := Scheme.Modules.pullbackOplaxMonoidal g
  have hp := nativeZariskiModuleLift_pushforward_tensor g
  have ordinary := fun X Y => nativeZariskiLift_pullback_tensor_of_pushforward g X Y hp
  have t1 := tμ.choose_spec.1
  have c1 := cμ.choose_spec.1
  have d1 := spec.choose_spec.choose_spec.1 K M
  dsimp only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj] at d1
  have sq := cochainTensorComparisonSquare (nativeZariskiModuleLift T) (modulePullback RT RC φ)
    (Scheme.Modules.pullback g) (nativeZariskiModuleLift C) (nativeZariskiLift_pullback g)
    K.obj M.obj (nativeZariskiModuleLiftTensor T) (Functor.LaxMonoidal.μ (modulePullback RT RC φ))
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)) (nativeZariskiModuleLiftTensor C)
    μT klμ δ μC
  refine sq ?_ ?_ ?_ ?_ ?_
  · exact t1
  · exact flatKFlatCochainPullbackMu_ιTensorObj RT RC φ ⟨k,hk⟩ ⟨l,hl⟩
  · exact d1
  · exact c1
  · intro p q
    have ho := ordinary (K.obj.X p) (M.obj.X q)
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact ho

end HodgeAtoms

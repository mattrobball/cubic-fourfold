module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatTensorComposite_factor
public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard schemeDerivedMonoidal
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "LZ[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

@[defeq] private theorem schemeCochainTensor_obj (C : Scheme.{0})
    (X Y : (SchemeFlatCochain.sourceData C.sheaf).flatKFlat.FullSubcategory) :
    letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) :=
      (SchemeFlatCochain.sourceData C.sheaf).monoidal
    letI : (SchemeFlatCochain.sourceData C.sheaf).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
    letI P := HomologicalComplex.tensorObj (C := C.Modules) X.obj Y.obj
    (X ⊗ Y).obj = P := rfl

/-- Compute the tensor comparison after following derived pullback by a lax
monoidal functor whose comparison on the two pulled-back resolutions is known. -/
theorem schemeDerivedPullback_thenLax_tensor
    {C T : Scheme.{0}} (g : C ⟶ T)
    (hs : schemeDerivedPullbackIsStrong g)
    {D : Type*} [Category* D] [MonoidalCategory D]
    (J : DerivedCategory C.Modules ⥤ D) [J.LaxMonoidal]
    (R : CochainComplex C.Modules ℤ ⥤ D) (j : DerivedCategory.Q ⋙ J ≅ R)
    (K M : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory) :
  let Z := LZ[g]
  letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
  letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
  let CT := (SchemeFlatCochain.sourceData T.sheaf).flatKFlat
  let CC := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf T.sheaf)) ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) := (SchemeFlatCochain.sourceData C.sheaf).monoidal
  letI : CT.IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : CC.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  let U := (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let a := (U ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q
    (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ))
  let spec := (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G := CC.lift (CT.ι ⋙ U) spec.choose
  letI : G.OplaxMonoidal := spec.choose_spec.choose
  let KM := HomologicalComplex.tensorObj (C := T.Modules) K.obj M.obj
  let UKM := HomologicalComplex.tensorObj (C := C.Modules) (U.obj K.obj) (U.obj M.obj)
  let δ : U.obj KM ⟶ UKM := (Functor.OplaxMonoidal.δ G K M).hom
  let s := (schemeDerivedFlatTensorIso T K.obj M.obj K.property M.property).hom
  let w := (schemeDerivedFlatTensorIso C (U.obj K.obj) (U.obj M.obj) (spec.choose K) (spec.choose M)).hom
  let B := Z ⋙ J
  let gd (X : CochainComplex T.Modules ℤ) := J.map (a.app X) ≫ j.hom.app (U.obj X)
  ∀ (p : R.obj (U.obj K.obj) ⊗ R.obj (U.obj M.obj) ⟶ R.obj UKM),
    Functor.LaxMonoidal.μ J (DerivedCategory.Q.obj (U.obj K.obj)) (DerivedCategory.Q.obj (U.obj M.obj)) ≫
        J.map w ≫ j.hom.app UKM =
      (j.hom.app (U.obj K.obj) ⊗ₘ j.hom.app (U.obj M.obj)) ≫ p →
    (Functor.LaxMonoidal.μ B (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
      B.map s ≫ gd KM ≫ R.map δ = (gd K.obj ⊗ₘ gd M.obj) ≫ p) ∧
    IsIso (B.map s ≫ gd KM ≫ R.map δ) := by
  intro Z CT CC U a spec G KM UKM δ s w B gd
  have ha : IsIso (a.app K.obj) := schemeDerivedPullbackCounit_isIso g K
  have hb : IsIso (a.app M.obj) := schemeDerivedPullbackCounit_isIso g M
  have hw : IsIso w := by unfold w; infer_instance
  have hH := schemeDerivedPullback_flatTensorIso g K M
  have factor := @flatTensorComposite_factor
    (DerivedCategory T.Modules) (DerivedCategory C.Modules) D
    (CochainComplex T.Modules ℤ) (CochainComplex C.Modules ℤ)
    _ _ _ _ _ (schemeDerivedMonoidal T) (schemeDerivedMonoidal C) _
    Z (schemeDerivedPullbackOplax g) hs.2 hs.1 J _ DerivedCategory.Q U DerivedCategory.Q R a j
    K.obj M.obj KM UKM s w δ ha hb hw
  refine factor ?_
  dsimp only [↓schemeCochainTensor_obj C, ObjectProperty.lift_obj_obj, Functor.comp_obj,
    ObjectProperty.ι_obj] at hH
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact hH
end HodgeAtoms

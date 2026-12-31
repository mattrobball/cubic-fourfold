module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorCochain
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorChase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorData
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import Mathlib.CategoryTheory.Localization.Bifunctor

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The derived pullback counit is an isomorphism at a flat-term K-flat complex, for the
direct localization functor from complexes. -/
theorem schemeDerivedPullbackCounit_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat.FullSubcategory) :
    IsIso (α[f].app K.obj) :=
  isIso_middle_of_comp _ _ _
    (schemeDerivedPullbackCounitIso f (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
      (fun K => K.property) K)

/-- The tensor comparison for the composite derived pullback on flat-term K-flat complexes. -/
theorem schemeDerivedPullbackComp_tensor_flat {S'' S' S : Scheme.{u}}
    (h : S'' ⟶ S') (g : S' ⟶ S)
    (K M : (SchemeFlatCochain.sourceData S.sheaf).flatKFlat.FullSubcategory) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : (L[h]).OplaxMonoidal := schemeDerivedPullbackOplax h
    letI : (L[h ≫ g]).OplaxMonoidal := schemeDerivedPullbackOplax (h ≫ g)
    let p := (Scheme.Modules.derivedPullbackComp h g).hom
    L[h].map (Functor.OplaxMonoidal.δ L[g] (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj)) ≫
        Functor.OplaxMonoidal.δ L[h] (L[g].obj (DerivedCategory.Q.obj K.obj))
          (L[g].obj (DerivedCategory.Q.obj M.obj)) ≫
        (p.app (DerivedCategory.Q.obj K.obj) ⊗ₘ p.app (DerivedCategory.Q.obj M.obj)) =
      p.app (DerivedCategory.Q.obj K.obj ⊗ DerivedCategory.Q.obj M.obj) ≫
        Functor.OplaxMonoidal.δ L[h ≫ g] (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : (L[h]).OplaxMonoidal := schemeDerivedPullbackOplax h
  letI : (L[h ≫ g]).OplaxMonoidal := schemeDerivedPullbackOplax (h ≫ g)
  obtain ⟨hg, gg, hsg, htg⟩ := schemeDerivedPullbackOplax_data g
  obtain ⟨hh, gh, hsh, hth⟩ := schemeDerivedPullbackOplax_data h
  obtain ⟨hhg, ghg, hshg, hthg⟩ := schemeDerivedPullbackOplax_data (h ≫ g)
  let Kg : (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat.FullSubcategory :=
    ⟨((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj,
      hg K⟩
  let Mg : (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat.FullSubcategory :=
    ⟨((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj M.obj,
      hg M⟩
  have hK := Scheme.Modules.derivedPullbackComp_hom_app_counit h g K.obj
  have hM := Scheme.Modules.derivedPullbackComp_hom_app_counit h g M.obj
  have hT := Scheme.Modules.derivedPullbackComp_hom_app_counit h g
    (HomologicalComplex.tensorObj K.obj M.obj)
  have h₁ := htg K M
  have h₂ := hth Kg Mg
  have h₃ := hthg K M
  have hd := schemeDerivedPullbackComp_tensor_cochain h g K M hg hh hhg gg gh ghg hsg hsh hshg
  have hk := ringedSiteDerivedFlatTensorIso_naturality S''.sheaf
    ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
      (ComplexShape.up ℤ)).hom.app K.obj)
    ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
      (ComplexShape.up ℤ)).hom.app M.obj)
    (hh Kg) (hh Mg) (hhg K) (hhg M)
  exact oplax_comp_tensor_of_counits L[g] L[h] L[h ≫ g]
    (Scheme.Modules.derivedPullbackComp h g).hom
    (schemeDerivedPullbackCounit_isIso (h ≫ g) K) (schemeDerivedPullbackCounit_isIso (h ≫ g) M)
    (Iso.isIso_hom _) h₁ h₂ h₃ hK hM hT hk
    (Functor.totalLeftDerivedCounit _ _ _ |>.naturality _)
    (map_three_eq_two DerivedCategory.Q hd)

end HodgeAtoms

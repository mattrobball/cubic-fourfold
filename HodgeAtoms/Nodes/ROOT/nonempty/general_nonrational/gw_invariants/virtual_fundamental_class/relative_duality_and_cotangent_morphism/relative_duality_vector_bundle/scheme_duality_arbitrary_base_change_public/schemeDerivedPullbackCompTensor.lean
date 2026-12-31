module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorCochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorNat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorFlat
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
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

/-- Composition of derived pullbacks is compatible with the tensor comparisons. -/
@[blueprint "HodgeAtoms.schemeDerivedPullbackComp_tensor"]
theorem schemeDerivedPullbackComp_tensor {S'' S' S : Scheme.{u}}
    (h : S'' ⟶ S') (g : S' ⟶ S) (U V : DerivedCategory S.Modules) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : (L[h]).OplaxMonoidal := schemeDerivedPullbackOplax h
    letI : (L[h ≫ g]).OplaxMonoidal := schemeDerivedPullbackOplax (h ≫ g)
    let p := (Scheme.Modules.derivedPullbackComp h g).hom
    L[h].map (Functor.OplaxMonoidal.δ L[g] U V) ≫
        Functor.OplaxMonoidal.δ L[h] (L[g].obj U) (L[g].obj V) ≫
        (p.app U ⊗ₘ p.app V) =
      p.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ L[h ≫ g] U V := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : (L[h]).OplaxMonoidal := schemeDerivedPullbackOplax h
  letI : (L[h ≫ g]).OplaxMonoidal := schemeDerivedPullbackOplax (h ≫ g)
  let p := (Scheme.Modules.derivedPullbackComp h g).hom
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let CS := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let QS : CS.FullSubcategory ⥤ DerivedCategory S.Modules :=
    (SchemeFlatCochain.localizationData S.sheaf).functor
  let QS₀ : CS.FullSubcategory ⥤ DerivedCategory S.Modules :=
    CS.ι ⋙ HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  have eQS : QS ≅ QS₀ := Iso.refl _
  let W := (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CS.ι
  haveI : QS₀.IsLocalization W :=
    (SchemeFlatCochain.localizationData S.sheaf).isLocalization
  let Qc : CS.FullSubcategory ⥤ DerivedCategory S.Modules := CS.ι ⋙ DerivedCategory.Q
  let eSc : QS₀ ≅ Qc :=
    Functor.isoWhiskerLeft CS.ι (DerivedCategory.quotientCompQhIso AY)
  haveI : Qc.IsLocalization W := Functor.IsLocalization.of_iso W eSc
  haveI : W.ContainsIdentities := inferInstance
  exact oplax_comp_tensor_of_isLocalization Qc W p
    (fun K M => schemeDerivedPullbackComp_tensor_flat h g K M) U V

end HodgeAtoms

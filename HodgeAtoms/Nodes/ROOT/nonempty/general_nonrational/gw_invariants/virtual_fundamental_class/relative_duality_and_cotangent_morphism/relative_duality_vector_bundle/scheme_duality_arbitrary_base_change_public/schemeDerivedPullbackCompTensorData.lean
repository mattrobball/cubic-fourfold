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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensorSummand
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

/-- The oplax monoidal structure on derived pullback comes with a tensor comparison on
flat-term K-flat complexes that is, on each summand, the comparison of the module pullback, and
that computes the derived comparison through the derived pullback counits. -/
theorem schemeDerivedPullbackOplax_data {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let CS := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
    let CS' := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let Pg : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData Y.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    letI : (MonoidalCategory.curriedTensor AY).Additive := inferInstance
    letI : (MonoidalCategory.curriedTensor AX).Additive := inferInstance
    letI : ∀ A : AY, ((MonoidalCategory.curriedTensor AY).obj A).Additive := fun _ => inferInstance
    letI : ∀ A : AX, ((MonoidalCategory.curriedTensor AX).obj A).Additive := fun _ => inferInstance
    letI : CS.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
    letI : CS'.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
    letI : (Scheme.Modules.pullback f).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
    letI : MonoidalCategory (DerivedCategory Y.Modules) := schemeDerivedMonoidal Y
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    ∃ (hg : ∀ A : CS.FullSubcategory, CS' (Pg.obj A.obj))
      (gg : (CS'.lift (CS.ι ⋙ Pg) hg).OplaxMonoidal),
      let Gg := CS'.lift (CS.ι ⋙ Pg) hg
      letI : Gg.OplaxMonoidal := gg
      (∀ (K M : CS.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        (Scheme.Modules.pullback f).map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ Gg K M).hom.f n =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ∧
      ∀ (K M : CS.FullSubcategory),
        Functor.OplaxMonoidal.δ L[f] (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
          (α[f].app K.obj ⊗ₘ α[f].app M.obj) ≫
          (schemeDerivedFlatTensorIso X (Pg.obj K.obj) (Pg.obj M.obj) (hg K) (hg M)).hom =
        L[f].map (schemeDerivedFlatTensorIso Y K.obj M.obj K.property M.property).hom ≫
          α[f].app (HomologicalComplex.tensorObj K.obj M.obj) ≫
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ Gg K M).hom :=
  ⟨_, _, schemeDerivedPullbackOplax_summand f, schemeDerivedPullback_flatTensorIso f⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_localized_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable (T : Scheme.{u})
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))]

/-- The universe lift of derived categories intertwines the two derived tensor products. -/
def zariskiULiftTensorIso :
    ((schemeULiftModuleEquiv T).functor.mapDerivedCategory.prod
        (schemeULiftModuleEquiv T).functor.mapDerivedCategory) ⋙
        @tensor _ _ (Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)) ≅
      @tensor _ _ (derived_monoidal_structure.{u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) ⋙
        (schemeULiftModuleEquiv T).functor.mapDerivedCategory := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (CochainComplex A ℤ) :=
    (HodgeAtoms.SchemeFlatCochain.sourceData R).monoidal
  let S := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure R
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1} R
  let q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  let eQ : data.functor ≅ q :=
    Functor.isoWhiskerLeft S.ι (DerivedCategory.quotientCompQhIso A)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage S.ι
  haveI : data.functor.IsLocalization W := data.isLocalization
  haveI : q.IsLocalization W := Functor.IsLocalization.of_iso W eQ
  letI : q.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} R
  let e := schemeULiftModuleEquiv T
  let i := e.functor.mapDerivedCategory
  let Q' := S.ι ⋙ e.functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  let a : q ⋙ i ≅ Q' := Functor.isoWhiskerLeft S.ι e.functor.mapDerivedCategoryFactors
  exact localizedTensorIso q W
    (tensor (DerivedCategory (schemeULift T).Modules)) i Q' a
    (fun K M => zariskiULiftTensorObjIso T K.obj M.obj K.property.1 K.property.2
      M.property.1 M.property.2)
    (fun {K K' M M'} f g => zariskiULiftTensorObjIso_naturality T
      K.property.1 K.property.2 K'.property.1 K'.property.2
      M.property.1 M.property.2 M'.property.1 M'.property.2 f.hom g.hom)

/-- `zariskiULiftTensorIso` at a pair of flat-term K-flat complexes. -/
theorem zariskiULiftTensorIso_hom_app
    (K M : (HodgeAtoms.SchemeFlatCochain.sourceData
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).flatKFlat.FullSubcategory) :
    let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let PcT := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
    letI := (HodgeAtoms.SchemeFlatCochain.sourceData R).monoidal
    letI : PcT.IsMonoidal := _root_.flat_kflat_monoidal_closure R
    letI : (PcT.ι ⋙ DerivedCategory.Q).Monoidal :=
      _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} R
    let q : PcT.FullSubcategory ⥤ DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R)) :=
      PcT.ι ⋙ DerivedCategory.Q
    let e := (schemeULiftModuleEquiv T).functor
    (zariskiULiftTensorIso T).hom.app (q.obj K, q.obj M) =
      (e.mapDerivedCategoryFactors.hom.app K.obj ⊗ₘ
          e.mapDerivedCategoryFactors.hom.app M.obj) ≫
        (zariskiULiftTensorObjIso T K.obj M.obj K.property.1 K.property.2
          M.property.1 M.property.2).hom ≫
        e.mapDerivedCategoryFactors.inv.app (K.obj ⊗ M.obj) ≫
        e.mapDerivedCategory.map (Functor.OplaxMonoidal.δ q K M) := by
  intro R PcT q e
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData R).monoidal
  let _ : PcT.IsMonoidal := _root_.flat_kflat_monoidal_closure R
  let _ : q.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} R
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1} R
  let eQ : data.functor ≅ q :=
    Functor.isoWhiskerLeft PcT.ι (DerivedCategory.quotientCompQhIso A)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage PcT.ι
  have : data.functor.IsLocalization W := data.isLocalization
  have : q.IsLocalization W := Functor.IsLocalization.of_iso W eQ
  let i := (schemeULiftModuleEquiv T).functor.mapDerivedCategory
  let Q' := PcT.ι ⋙
    (schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q
  let a : q ⋙ i ≅ Q' :=
    Functor.isoWhiskerLeft PcT.ι (schemeULiftModuleEquiv T).functor.mapDerivedCategoryFactors
  exact localizedTensorIso_hom_app q W
    (tensor (DerivedCategory (schemeULift T).Modules)) i Q' a
    (fun K M => zariskiULiftTensorObjIso T K.obj M.obj K.property.1 K.property.2
      M.property.1 M.property.2)
    (fun {K K' M M'} f g => zariskiULiftTensorObjIso_naturality T
      K.property.1 K.property.2 K'.property.1 K'.property.2
      M.property.1 M.property.2 M'.property.1 M'.property.2 f.hom g.hom) K M

end HodgeAtoms.SchemeEtaleZariski

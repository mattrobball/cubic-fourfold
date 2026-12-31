module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_q
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_complex_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_flat_pullback_delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_tensor_compat_formulas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Prod

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal
  abelianStructureSheafRing

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ in
/-- `tensor_compat_of_formulas` with one map in place of each composite of two. -/
private theorem tensor_compat_of_maps {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
    {iS : C ⥤ C'} {iX : D ⥤ D'} {L : C ⥤ D} {gs : C' ⥤ D'} (c : iS ⋙ gs ≅ L ⋙ iX)
    (P Q Z : C) (d : Z ≅ P ⊗ Q) (δL : L.obj (P ⊗ Q) ⟶ L.obj P ⊗ L.obj Q)
    (eS : iS.obj P ⊗ iS.obj Q ≅ iS.obj (P ⊗ Q))
    (eX : iX.obj (L.obj P) ⊗ iX.obj (L.obj Q) ≅ iX.obj (L.obj P ⊗ L.obj Q))
    (δg : gs.obj (iS.obj P ⊗ iS.obj Q) ⟶ gs.obj (iS.obj P) ⊗ gs.obj (iS.obj Q))
    {FP FQ FZ V : D} (κP : L.obj P ≅ FP) (κQ : L.obj Q ≅ FQ) (κZ : L.obj Z ≅ FZ)
    (m : FZ ⟶ V) (v : V ⟶ FP ⊗ FQ)
    (hpsm : L.map d.hom ≫ δL ≫ (κP.hom ⊗ₘ κQ.hom) = κZ.hom ≫ m ≫ v)
    {A B W : C'} (aP : iS.obj P ≅ A) (aQ : iS.obj Q ≅ B) (aZ : iS.obj Z ≅ W) (t : A ⊗ B ≅ W)
    (hS : eS.hom = (aP.hom ⊗ₘ aQ.hom) ≫ t.hom ≫ aZ.inv ≫ iS.map d.hom)
    (δg' : gs.obj (A ⊗ B) ⟶ gs.obj A ⊗ gs.obj B)
    (hδ : gs.map (aP.hom ⊗ₘ aQ.hom) ≫ δg' = δg ≫ (gs.map aP.hom ⊗ₘ gs.map aQ.hom))
    {A' B' T' : D'} (bP : iX.obj FP ≅ A') (bQ : iX.obj FQ ≅ B') (bV : iX.obj V ≅ T')
    (t' : A' ⊗ B' ⟶ T') (eF : iX.obj FP ⊗ iX.obj FQ ⟶ iX.obj (FP ⊗ FQ))
    (hX : eF = (bP.hom ⊗ₘ bQ.hom) ≫ t' ≫ bV.inv ≫ iX.map v)
    (heX : (iX.map κP.hom ⊗ₘ iX.map κQ.hom) ≫ eF = eX.hom ≫ iX.map (κP.hom ⊗ₘ κQ.hom))
    {Az : D'} (σx : gs.obj A ⟶ A') (σy : gs.obj B ⟶ B') (σz : gs.obj W ⟶ Az)
    (bZ : iX.obj FZ ≅ Az)
    (hqP : c.hom.app P ≫ iX.map κP.hom = gs.map aP.hom ≫ σx ≫ bP.inv)
    (hqQ : c.hom.app Q ≫ iX.map κQ.hom = gs.map aQ.hom ≫ σy ≫ bQ.inv)
    (hqZ : c.hom.app Z ≫ iX.map κZ.hom = gs.map aZ.hom ≫ σz ≫ bZ.inv)
    (eδ : Az ⟶ T') (hm : bZ.inv ≫ iX.map m = eδ ≫ bV.inv)
    (hkey : σz ≫ eδ =
      gs.map t.inv ≫ δg' ≫ (σx ⊗ₘ σy) ≫ t') :
    c.hom.app (P ⊗ Q) ≫ iX.map δL =
      gs.map eS.inv ≫ δg ≫ (c.hom.app P ⊗ₘ c.hom.app Q) ≫ eX.hom := by
  refine tensor_compat_of_formulas c P Q Z d δL eS eX δg κP κQ κZ m v hpsm aP aQ aZ t hS δg' hδ
    bP bQ bV t' eF hX heX σx σy σz (𝟙 _) (𝟙 _) (𝟙 _) bZ ?_ ?_ ?_ eδ hm ?_
  · rw [Category.id_comp, hqP]
  · rw [Category.id_comp, hqQ]
  · rw [Category.id_comp, hqZ]
  · rw [Category.id_comp, Category.comp_id, Category.comp_id, hkey]

/-- The compatibility of the two pullback comparisons with the tensor comparisons on the classes
of flat K-flat complexes. -/
theorem zariskiULiftPullbackIso_tensor_flatKFlat {X S : Scheme.{u}} (f : X ⟶ S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]
    (x : (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).flatKFlat.FullSubcategory)
    (y : (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).flatKFlat.FullSubcategory) :
    letI := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    letI := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
    letI : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Monoidal :=
      (CategoryTheory.Sheaf.pullback_symmetric_monoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).toMonoidal
    (zariskiULiftPullbackIso f).hom.app ((DerivedCategory.Q.obj x.obj) ⊗ (DerivedCategory.Q.obj y.obj)) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory.map
          (Functor.OplaxMonoidal.δ (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (DerivedCategory.Q.obj x.obj) (DerivedCategory.Q.obj y.obj)) =
      (Stacks.Duality.derivedPullback (schemeULiftMap f)).map
          ((zariskiULiftTensorIso S).inv.app ((DerivedCategory.Q.obj x.obj), (DerivedCategory.Q.obj y.obj))) ≫
        (Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)).app
          ((schemeULiftModuleEquiv S).functor.mapDerivedCategory.obj (DerivedCategory.Q.obj x.obj),
            (schemeULiftModuleEquiv S).functor.mapDerivedCategory.obj (DerivedCategory.Q.obj y.obj)) ≫
        ((zariskiULiftPullbackIso f).hom.app (DerivedCategory.Q.obj x.obj) ⊗ₘ (zariskiULiftPullbackIso f).hom.app (DerivedCategory.Q.obj y.obj)) ≫
        (zariskiULiftTensorIso X).hom.app
          ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj (DerivedCategory.Q.obj x.obj), (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj (DerivedCategory.Q.obj y.obj)) := by
  let _ := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
  let _ : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Monoidal :=
    (CategoryTheory.Sheaf.pullback_symmetric_monoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).toMonoidal
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift S).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift X).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).flatKFlat
  let PcX := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).flatKFlat
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).monoidal
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ : PcX.IsMonoidal := flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let qS : PcS.FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
    PcS.ι ⋙ DerivedCategory.Q
  let qX : PcX.FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    PcX.ι ⋙ DerivedCategory.Q
  let _ : qS.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ : qX.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let F : PcS.FullSubcategory ⥤ PcX.FullSubcategory :=
    CategoryTheory.Sheaf.flatKFlatCochainPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ : F.Monoidal := CategoryTheory.Sheaf.flatKFlatCochainPullbackMonoidal
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let eQ : data.functor ≅ qS :=
    Functor.isoWhiskerLeft PcS.ι (DerivedCategory.quotientCompQhIso _)
  let W := (HomologicalComplex.quasiIso
    (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) (ComplexShape.up ℤ)).inverseImage PcS.ι
  have : data.functor.IsLocalization W := data.isLocalization
  have : qS.IsLocalization W := Functor.IsLocalization.of_iso W eQ
  let _ : (Stacks.RingedSpaceModuleAdjunction.modulePullback
      (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs
      ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
  let _ : (CategoryTheory.Sheaf.modulePullback
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  let c := zariskiULiftPullbackIso f
  let L := (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
  let gs := Stacks.Duality.derivedPullback (schemeULiftMap f)
  let i := (schemeULiftModuleEquiv S).functor.mapDerivedCategory
  let j := (schemeULiftModuleEquiv X).functor.mapDerivedCategory
  let τ := Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)
  let κ : ∀ z : PcS.FullSubcategory, L.obj (qS.obj z) ⟶ qX.obj (F.obj z) := fun z =>
    L.map ((DerivedCategory.quotientCompQhIso _).inv.app z.obj) ≫
      (CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).app z ≫
      (DerivedCategory.quotientCompQhIso _).hom.app (F.obj z).obj
  have hκ : ∀ z, IsIso (κ z) := by
    intro z
    have := CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparisonIsIso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    dsimp only [κ]
    infer_instance
  let gg := (schemeULiftMap f).toLRSHom.toShHom
  let G := (Stacks.StacksDraft.KFlat.modulePullback gg).mapHomologicalComplex (ComplexShape.up ℤ)
  let eS := (schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)
  let eX := (schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)
  have hxS : ∀ z : PcS.FullSubcategory, Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace)) (eS.obj z.obj) := fun z =>
    (Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift S).sheaf _).2
      (kFlatComplex_schemeULiftModuleEquiv z.obj z.property.1 z.property.2)
  let aS := fun K => (schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactors.app K
  let aX := fun K => (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactors.app K
  let bS : ∀ w : PcS.FullSubcategory, i.obj (qS.obj w) ≅ DerivedCategory.Q.obj (eS.obj w.obj) :=
    fun w => aS w.obj
  let bX : ∀ w : PcX.FullSubcategory, j.obj (qX.obj w) ≅ DerivedCategory.Q.obj (eX.obj w.obj) :=
    fun w => aX w.obj
  let σ : ∀ z : PcS.FullSubcategory, gs.obj (DerivedCategory.Q.obj (eS.obj z.obj)) ⟶
      DerivedCategory.Q.obj (eX.obj (F.obj z).obj) := fun z =>
    zariskiULiftPullbackComplexMap f z.obj (hxS z)
  have hq : ∀ z : PcS.FullSubcategory, c.hom.app (qS.obj z) ≫ j.map (κ z) =
      gs.map (bS z).hom ≫ σ z ≫ (bX (F.obj z)).inv := fun z =>
    zariskiULiftPullbackIso_hom_app_Q_complexMap f z.obj z.property.1 z.property.2 (hxS z)
  let tS : DerivedCategory.Q.obj (eS.obj x.obj) ⊗ DerivedCategory.Q.obj (eS.obj y.obj) ≅
      DerivedCategory.Q.obj (eS.obj (x ⊗ y).obj) :=
    zariskiULiftTensorObjIso S x.obj y.obj x.property.1 x.property.2 y.property.1 y.property.2
  let tX : DerivedCategory.Q.obj (eX.obj (F.obj x).obj) ⊗ DerivedCategory.Q.obj (eX.obj (F.obj y).obj) ≅
      DerivedCategory.Q.obj (eX.obj (F.obj x ⊗ F.obj y).obj) :=
    zariskiULiftTensorObjIso X (F.obj x).obj (F.obj y).obj (F.obj x).property.1
      (F.obj x).property.2 (F.obj y).property.1 (F.obj y).property.2
  let εδ : DerivedCategory.Q.obj (eX.obj (F.obj (x ⊗ y)).obj) ⟶
      DerivedCategory.Q.obj (eX.obj (F.obj x ⊗ F.obj y).obj) :=
    DerivedCategory.Q.map (eX.map (Functor.OplaxMonoidal.δ F x y).hom)
  have hm : (bX (F.obj (x ⊗ y))).inv ≫ j.map (qX.map (Functor.OplaxMonoidal.δ F x y)) =
      εδ ≫ (bX (F.obj x ⊗ F.obj y)).inv :=
    ((schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactors.inv.naturality
      (Functor.OplaxMonoidal.δ F x y).hom).symm
  have hS' : (zariskiULiftTensorIso S).hom.app (qS.obj x, qS.obj y) =
      ((bS x).hom ⊗ₘ (bS y).hom) ≫ tS.hom ≫ (bS (x ⊗ y)).inv ≫
        i.map (Functor.OplaxMonoidal.δ qS x y) :=
    zariskiULiftTensorIso_hom_app S x y
  have hX' : (zariskiULiftTensorIso X).hom.app (qX.obj (F.obj x), qX.obj (F.obj y)) =
      ((bX (F.obj x)).hom ⊗ₘ (bX (F.obj y)).hom) ≫ tX.hom ≫ (bX (F.obj x ⊗ F.obj y)).inv ≫
        j.map (Functor.OplaxMonoidal.δ qX (F.obj x) (F.obj y)) :=
    zariskiULiftTensorIso_hom_app X (F.obj x) (F.obj y)
  have hnS : gs.map ((bS x).hom ⊗ₘ (bS y).hom) ≫
        τ.app (DerivedCategory.Q.obj (eS.obj x.obj), DerivedCategory.Q.obj (eS.obj y.obj)) =
      τ.app (i.obj (qS.obj x), i.obj (qS.obj y)) ≫ (gs.map (bS x).hom ⊗ₘ gs.map (bS y).hom) :=
    τ.naturality ((bS x).hom ×ₘ (bS y).hom)
  have hnX : (j.map (κ x) ⊗ₘ j.map (κ y)) ≫
        (zariskiULiftTensorIso X).hom.app (qX.obj (F.obj x), qX.obj (F.obj y)) =
      (zariskiULiftTensorIso X).hom.app (L.obj (qS.obj x), L.obj (qS.obj y)) ≫
        j.map (κ x ⊗ₘ κ y) :=
    (zariskiULiftTensorIso X).hom.naturality ((κ x) ×ₘ (κ y))
  have hpsm := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_δ_flatKFlat (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f) x y
  have hδ := CategoryTheory.Sheaf.flatKFlatCochainPullback_δ_hom
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f) x y
  have hkey' : σ (x ⊗ y) ≫ εδ =
      gs.map tS.inv ≫
        τ.app (DerivedCategory.Q.obj (eS.obj x.obj), DerivedCategory.Q.obj (eS.obj y.obj)) ≫
        (σ x ⊗ₘ σ y) ≫ tX.hom := by
    let _ := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    let _ := CategoryTheory.Sheaf.modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    let _ : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).IsLeftAdjoint :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).isLeftAdjoint
    have hk := zariskiULiftPullbackComplexMap_tensor f x.obj y.obj x.property.1 x.property.2
      y.property.1 y.property.2 (F.obj x).property.1 (F.obj x).property.2 (F.obj y).property.1
      (F.obj y).property.2 (hxS x) (hxS y) (hxS (x ⊗ y))
    have hε : εδ = DerivedCategory.Q.map (eX.map (Functor.OplaxMonoidal.δ
        (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).mapHomologicalComplex
            (ComplexShape.up ℤ)) x.obj y.obj)) :=
      congrArg (fun k => DerivedCategory.Q.map (eX.map k)) hδ
    exact (congrArg (σ (x ⊗ y) ≫ ·) hε).trans hk
  have := hκ x
  have := hκ y
  have := hκ (x ⊗ y)
  let c' : i ⋙ gs ≅ L ⋙ j := c
  let kx : L.obj (qS.obj x) ≅ qX.obj (F.obj x) := asIso (κ x)
  let ky : L.obj (qS.obj y) ≅ qX.obj (F.obj y) := asIso (κ y)
  let kz : L.obj (qS.obj (x ⊗ y)) ≅ qX.obj (F.obj (x ⊗ y)) := asIso (κ (x ⊗ y))
  let dS : qS.obj (x ⊗ y) ≅ qS.obj x ⊗ qS.obj y := (Functor.Monoidal.μIso qS x y).symm
  let δL : L.obj (qS.obj x ⊗ qS.obj y) ⟶ L.obj (qS.obj x) ⊗ L.obj (qS.obj y) :=
    Functor.OplaxMonoidal.δ L (qS.obj x) (qS.obj y)
  let mF : qX.obj (F.obj (x ⊗ y)) ⟶ qX.obj (F.obj x ⊗ F.obj y) :=
    qX.map (Functor.OplaxMonoidal.δ F x y)
  let vX : qX.obj (F.obj x ⊗ F.obj y) ⟶ qX.obj (F.obj x) ⊗ qX.obj (F.obj y) :=
    Functor.OplaxMonoidal.δ qX (F.obj x) (F.obj y)
  let eSS : i.obj (qS.obj x) ⊗ i.obj (qS.obj y) ≅ i.obj (qS.obj x ⊗ qS.obj y) :=
    (zariskiULiftTensorIso S).app (qS.obj x, qS.obj y)
  let eXX : j.obj (L.obj (qS.obj x)) ⊗ j.obj (L.obj (qS.obj y)) ≅
      j.obj (L.obj (qS.obj x) ⊗ L.obj (qS.obj y)) :=
    (zariskiULiftTensorIso X).app (L.obj (qS.obj x), L.obj (qS.obj y))
  let eF : j.obj (qX.obj (F.obj x)) ⊗ j.obj (qX.obj (F.obj y)) ⟶
      j.obj (qX.obj (F.obj x) ⊗ qX.obj (F.obj y)) :=
    (zariskiULiftTensorIso X).hom.app (qX.obj (F.obj x), qX.obj (F.obj y))
  let τq : gs.obj (i.obj (qS.obj x) ⊗ i.obj (qS.obj y)) ⟶
      gs.obj (i.obj (qS.obj x)) ⊗ gs.obj (i.obj (qS.obj y)) :=
    τ.app (i.obj (qS.obj x), i.obj (qS.obj y))
  let τe : gs.obj (DerivedCategory.Q.obj (eS.obj x.obj) ⊗ DerivedCategory.Q.obj (eS.obj y.obj)) ⟶
      gs.obj (DerivedCategory.Q.obj (eS.obj x.obj)) ⊗
        gs.obj (DerivedCategory.Q.obj (eS.obj y.obj)) :=
    τ.app (DerivedCategory.Q.obj (eS.obj x.obj), DerivedCategory.Q.obj (eS.obj y.obj))
  let tXh : DerivedCategory.Q.obj (eX.obj (F.obj x).obj) ⊗
      DerivedCategory.Q.obj (eX.obj (F.obj y).obj) ⟶
      DerivedCategory.Q.obj (eX.obj (F.obj x ⊗ F.obj y).obj) := tX.hom
  have r1 : L.map dS.hom ≫ δL ≫ (kx.hom ⊗ₘ ky.hom) = kz.hom ≫ mF ≫ vX := hpsm
  have r2 : eSS.hom = ((bS x).hom ⊗ₘ (bS y).hom) ≫ tS.hom ≫ (bS (x ⊗ y)).inv ≫
      i.map dS.hom := hS'
  have r3 : gs.map ((bS x).hom ⊗ₘ (bS y).hom) ≫ τe =
      τq ≫ (gs.map (bS x).hom ⊗ₘ gs.map (bS y).hom) := hnS
  have r4 : eF = ((bX (F.obj x)).hom ⊗ₘ (bX (F.obj y)).hom) ≫ tXh ≫
      (bX (F.obj x ⊗ F.obj y)).inv ≫ j.map vX := hX'
  have r5 : (j.map kx.hom ⊗ₘ j.map ky.hom) ≫ eF =
      eXX.hom ≫ j.map (kx.hom ⊗ₘ ky.hom) := hnX
  have r6 : c'.hom.app (qS.obj x) ≫ j.map kx.hom =
      gs.map (bS x).hom ≫ σ x ≫ (bX (F.obj x)).inv := hq x
  have r7 : c'.hom.app (qS.obj y) ≫ j.map ky.hom =
      gs.map (bS y).hom ≫ σ y ≫ (bX (F.obj y)).inv := hq y
  have r8 : c'.hom.app (qS.obj (x ⊗ y)) ≫ j.map kz.hom =
      gs.map (bS (x ⊗ y)).hom ≫ σ (x ⊗ y) ≫ (bX (F.obj (x ⊗ y))).inv := hq (x ⊗ y)
  have r9 : (bX (F.obj (x ⊗ y))).inv ≫ j.map mF = εδ ≫ (bX (F.obj x ⊗ F.obj y)).inv := hm
  have r10 : σ (x ⊗ y) ≫ εδ =
      gs.map tS.inv ≫ τe ≫ (σ x ⊗ₘ σ y) ≫ tXh := hkey'
  have key : c'.hom.app (qS.obj x ⊗ qS.obj y) ≫ j.map δL =
      gs.map eSS.inv ≫ τq ≫ (c'.hom.app (qS.obj x) ⊗ₘ c'.hom.app (qS.obj y)) ≫ eXX.hom :=
    tensor_compat_of_maps c' (qS.obj x) (qS.obj y) (qS.obj (x ⊗ y)) dS δL eSS eXX τq
      kx ky kz mF vX r1 (bS x) (bS y) (bS (x ⊗ y)) tS r2 τe r3 (bX (F.obj x)) (bX (F.obj y))
      (bX (F.obj x ⊗ F.obj y)) tXh eF r4 r5 (σ x) (σ y) (σ (x ⊗ y))
      (bX (F.obj (x ⊗ y))) r6 r7 r8 εδ r9 r10
  exact key

end HodgeAtoms.SchemeEtaleZariski

end

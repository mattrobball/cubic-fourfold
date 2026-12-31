module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_square_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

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

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]

/-- The comparison of derived pullbacks at a flat-term K-flat complex, read through the
localization `Q` of complexes. -/
theorem zariskiULiftPullbackIso_hom_app_Q
    (K : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : K.IsKFlat)
    (hF : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (K.X n))
    (hK' : Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace))
      (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    let RS := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    let RX := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
    let g := schemeULiftMap f
    let L := CategoryTheory.Sheaf.ringedToposTotalLeftPullback RS RX φ
    letI : (CategoryTheory.Sheaf.modulePullback RS RX φ).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso RS RX φ).choose
    letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback
        g.toLRSHom.toShHom).PreservesZeroMorphisms :=
      inferInstanceAs ((AlgebraicGeometry.Scheme.Modules.pullback g).PreservesZeroMorphisms)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift S).sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift X).sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
    let FK := ((CategoryTheory.Sheaf.modulePullback RS RX φ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K
    (zariskiULiftPullbackIso f).hom.app (DerivedCategory.Q.obj K) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory.map
          (L.map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
            (CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ).app
              ⟨K, hK, hF⟩ ≫
            (DerivedCategory.quotientCompQhIso _).hom.app FK) =
      (Stacks.Duality.derivedPullback g).map
          ((schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactors.hom.app K) ≫
        Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback g.toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex g.toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g.toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso g.toLRSHom.toShHom)
          hK' ≫
        DerivedCategory.Q.map
          (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g.toLRSHom.toShHom)
            (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom K) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactors.inv.app FK := by
  intro RS RX φ g L FK
  let _ : (CategoryTheory.Sheaf.modulePullback RS RX φ).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso RS RX φ).choose
  let _ : (Stacks.RingedSpaceModuleAdjunction.modulePullback
      g.toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs ((AlgebraicGeometry.Scheme.Modules.pullback g).PreservesZeroMorphisms)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift S).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift X).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  have h := zariskiULiftPullbackIso_hom_app f K hK hF
  have hn := (zariskiULiftPullbackIso f).hom.naturality
    ((DerivedCategory.quotientCompQhIso _).hom.app K)
  have h1 := (schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactorsh_hom_app K
  have h2 := (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactorsh_hom_app FK
  let gg := g.toLRSHom.toShHom
  let T := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison gg
  let eK := ((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let pb := squareApp (G := Stacks.StacksDraft.KFlat.modulePullback gg) (c := ComplexShape.up ℤ)
    (schemeULiftPullbackIso f).hom K
  have hpb : (NatIso.mapHomologicalComplex (schemeULiftPullbackIso f)
      (ComplexShape.up ℤ)).hom.app K = pb := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact (squareApp_f (schemeULiftPullbackIso f).hom K n).symm
  have hγ : Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback gg)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex gg)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback gg)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso gg) hK' =
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback gg).map
            ((DerivedCategory.quotientCompQhIso _).inv.app eK) ≫
          T.app ((HomotopyCategory.quotient _ _).obj eK) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            (((Stacks.StacksDraft.KFlat.modulePullback gg).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj eK) := by
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (congrArg (· ≫ _) (DerivedCategory.Qh.map_id _)).trans (Category.id_comp _)
  rw [hγ]
  let c := zariskiULiftPullbackIso f
  let iS := (schemeULiftModuleEquiv S).functor.mapDerivedCategory
  let iX := (schemeULiftModuleEquiv X).functor.mapDerivedCategory
  let gs := Stacks.Duality.derivedPullback g
  let qq := (DerivedCategory.quotientCompQhIso
    (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))).app K
  have e1 : c.hom.app (DerivedCategory.Q.obj K) =
      gs.map (iS.map qq.inv) ≫ c.hom.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient _ _).obj K)) ≫ iX.map (L.map qq.hom) := by
    have hn' : gs.map (iS.map qq.hom) ≫ c.hom.app (DerivedCategory.Q.obj K) =
        c.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
          iX.map (L.map qq.hom) := hn
    rw [← hn', ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have e2 : (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj FK) ≫
        iX.map ((DerivedCategory.quotientCompQhIso _).hom.app FK) =
      (DerivedCategory.quotientCompQhIso _).hom.app
          (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj FK) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactors.inv.app FK := by
    rw [← cancel_epi ((schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient _ _).obj FK)), Iso.hom_inv_id_app_assoc, h2]
    have m : ((schemeULiftModuleEquiv X).functor.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv.app FK = 𝟙 _ := rfl
    rw [m]
    erw [DerivedCategory.Qh.map_id]
    erw [Category.comp_id]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have e3 : gs.map (iS.map qq.inv) ≫ gs.map
        ((schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient _ _).obj K)) =
      gs.map ((schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactors.hom.app K) ≫
        gs.map ((DerivedCategory.quotientCompQhIso _).inv.app eK) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h1]
    have m : ((schemeULiftModuleEquiv S).functor.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := rfl
    rw [m]
    erw [DerivedCategory.Qh.map_id]
    erw [Category.comp_id]
    erw [← CategoryTheory.Functor.map_comp_assoc]
    erw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have e4 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map pb) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj FK) =
      (DerivedCategory.quotientCompQhIso _).hom.app
          (((Stacks.StacksDraft.KFlat.modulePullback gg).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj eK) ≫ DerivedCategory.Q.map pb :=
    (DerivedCategory.quotientCompQhIso _).hom.naturality pb
  have e5 : iX.map (L.map qq.hom) ≫
        iX.map (L.map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
          (CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ).app ⟨K, hK, hF⟩ ≫
          (DerivedCategory.quotientCompQhIso _).hom.app FK) =
      iX.map ((CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ).app
          ⟨K, hK, hF⟩) ≫ iX.map ((DerivedCategory.quotientCompQhIso _).hom.app FK) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg iX.map ?_
    erw [← CategoryTheory.Functor.map_comp_assoc]
    erw [Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  change c.hom.app (DerivedCategory.Q.obj K) ≫ iX.map _ = _
  rw [e1]
  simp only [Category.assoc]
  erw [e5]
  erw [reassoc_of% h]
  erw [hpb]
  erw [reassoc_of% e3, e2, reassoc_of% e4]
  rfl

end HodgeAtoms.SchemeEtaleZariski

end

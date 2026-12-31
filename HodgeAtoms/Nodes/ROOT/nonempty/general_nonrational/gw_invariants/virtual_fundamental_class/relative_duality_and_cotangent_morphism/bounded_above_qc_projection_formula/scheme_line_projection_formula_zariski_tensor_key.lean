module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_total
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_derived_pullback_key
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback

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

attribute [local instance] Stacks.SheafOfModules.Tensor.sheafTensor_additive
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
  TauCeti.SheafOfModules.monoidalPreadditive
  schemeULiftModuleEquiv_functor_additive

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The formula for the inverse of `zariskiULiftTensorObjIso`. -/
theorem zariskiULiftTensorObjIso_inv (T : Scheme.{u})
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    (hK : K.IsKFlat)
    (hKf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (K.X n))
    (hM : M.IsKFlat)
    (hMf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (M.X n)) :
    letI : HasDerivedCategory.{u + 1}
        (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift T)
    letI : ∀ (K L : CochainComplex
          (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) ℤ),
        HomologicalComplex.HasMapBifunctor K L
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift T).sheaf) (ComplexShape.up ℤ) := fun _ _ => inferInstance
    (zariskiULiftTensorObjIso T K M hK hKf hM hMf).inv =
      DerivedCategory.Q.map (zariskiULiftTotalIso T K M).hom ≫
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (schemeULift T).sheaf).comparison
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
            (kFlatComplex_schemeULiftModuleEquiv K hK hKf))
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
            (kFlatComplex_schemeULiftModuleEquiv M hM hMf))).inv := by
  refine Iso.inv_ext ?_
  rw [zariskiULiftTensorObjIso_hom, Category.assoc, ← DerivedCategory.Q.map_comp_assoc,
    Iso.inv_hom_id, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id]

/-- The comparison of pullbacks on complexes carries the derived tensor comparison of the
universe-lifted schemes to the termwise tensor comparison of the Zariski sites. -/
theorem zariskiULiftPullbackIso_tensorKey {X S : Scheme.{u}} (f : X ⟶ S)
    (K N : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : K.IsKFlat) (hKf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (K.X n))
    (hN : N.IsKFlat) (hNf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (N.X n))
    (hPK : letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
        (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
      CochainComplex.IsKFlat (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hPKf : letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
        (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
      ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 ((((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X n))
    (hPN : letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
        (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
      CochainComplex.IsKFlat (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N))
    (hPNf : letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
        (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
      ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 ((((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).X n))
    (hxK : Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hxN : Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj N))
    (hxKN : Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ N))) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).IsLeftAdjoint :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).isLeftAdjoint
    letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
      inferInstanceAs
        ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift S).sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift X).sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
    Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso (schemeULiftMap f).toLRSHom.toShHom) hxKN ≫
        DerivedCategory.Q.map (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
        (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom (K ⊗ N)) ≫
        DerivedCategory.Q.map (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map (Functor.OplaxMonoidal.δ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) K N)) =
      (Stacks.Duality.derivedPullback (schemeULiftMap f)).map
          (zariskiULiftTensorObjIso S K N hK hKf hN hNf).inv ≫
        (Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)).app
          (DerivedCategory.Q.obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K), DerivedCategory.Q.obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) ≫
        ((Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso (schemeULiftMap f).toLRSHom.toShHom) hxK ≫
            DerivedCategory.Q.map (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
        (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom K)) ⊗ₘ
          (Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (schemeULiftMap f).toLRSHom.toShHom)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso (schemeULiftMap f).toLRSHom.toShHom) hxN ≫
            DerivedCategory.Q.map (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
        (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom N))) ≫
        (zariskiULiftTensorObjIso X (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) hPK hPKf hPN hPNf).hom := by
  let _ := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ := CategoryTheory.Sheaf.modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  let _ : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).IsLeftAdjoint :=
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).isLeftAdjoint
  let _ : (Stacks.RingedSpaceModuleAdjunction.modulePullback (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs
        ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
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
  have hPKx : Stacks.SheafOfModules.KFlat (schemeULift X).sheaf (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    kFlatComplex_schemeULiftModuleEquiv (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) hPK hPKf
  have hPNx : Stacks.SheafOfModules.KFlat (schemeULift X).sheaf (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) :=
    kFlatComplex_schemeULiftModuleEquiv (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) hPN hPNf
  rw [zariskiULiftTensorObjIso_inv, zariskiULiftTensorObjIso_hom]
  exact derivedPullback_tensorKey (schemeULiftMap f).toLRSHom.toShHom
    _ _ _ _ _ _ hxK hxN hxKN
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift X).sheaf _).2 hPKx)
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift X).sheaf _).2 hPNx)
    _ (zariskiULiftTotalIso S K N) (zariskiULiftTotalIso X (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) _ _ _ _
    (zariskiULiftPullbackIso_tensorComplex f K N)

end HodgeAtoms.SchemeEtaleZariski

end

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_square_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_q
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_obj
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_key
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


/-- The comparison map from the derived pullback of the universe-lifted schemes, at the module
complex of a K-flat complex on the Zariski site, to the module complex of its termwise pullback. -/
noncomputable def zariskiULiftPullbackComplexMap {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hxK : Stacks.CochainComplex.KFlatBifunctor.KFlat
      (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
        (schemeULift S).toRingedSpace)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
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
    (Stacks.Duality.derivedPullback (schemeULiftMap f)).obj (DerivedCategory.Q.obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ⟶
      DerivedCategory.Q.obj (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
    letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
      inferInstanceAs
        ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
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
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso (schemeULiftMap f).toLRSHom.toShHom) hxK ≫
      DerivedCategory.Q.map (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
        (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom K)

/-- The map `zariskiULiftPullbackComplexMap` carries the derived tensor comparison of the
universe-lifted schemes to the termwise tensor comparison of the Zariski sites. -/
theorem zariskiULiftPullbackComplexMap_tensor {X S : Scheme.{u}} (f : X ⟶ S)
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
    zariskiULiftPullbackComplexMap f (K ⊗ N) hxKN ≫
        DerivedCategory.Q.map (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map (Functor.OplaxMonoidal.δ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) K N)) =
      (Stacks.Duality.derivedPullback (schemeULiftMap f)).map
          (zariskiULiftTensorObjIso S K N hK hKf hN hNf).inv ≫
        (Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)).app
          (DerivedCategory.Q.obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K), DerivedCategory.Q.obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) ≫
        ((zariskiULiftPullbackComplexMap f K hxK) ⊗ₘ
          (zariskiULiftPullbackComplexMap f N hxN)) ≫
        (zariskiULiftTensorObjIso X (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) hPK hPKf hPN hPNf).hom :=
  (Category.assoc _ _ _).trans
    (zariskiULiftPullbackIso_tensorKey f K N hK hKf hN hNf hPK hPKf hPN hPNf hxK hxN hxKN)

/-- The comparison of derived pullbacks at a flat-term K-flat complex, read through the
localization `Q` of complexes. -/
theorem zariskiULiftPullbackIso_hom_app_Q_complexMap {X S : Scheme.{u}} (f : X ⟶ S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]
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
        zariskiULiftPullbackComplexMap f K hK' ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactors.inv.app FK := by
  intro RS RX φ g L FK
  refine (zariskiULiftPullbackIso_hom_app_Q f K hK hF hK').trans ?_
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

end HodgeAtoms.SchemeEtaleZariski

end

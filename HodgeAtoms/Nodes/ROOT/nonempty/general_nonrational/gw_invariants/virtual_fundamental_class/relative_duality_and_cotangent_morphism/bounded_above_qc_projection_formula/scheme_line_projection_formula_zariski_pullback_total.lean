module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_square_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
import StacksFrontier.Homology.MapHomologicalComplexMonoidalTensorator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_total_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] monoidalModules monoidalPreadditiveModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal

attribute [local instance] Stacks.SheafOfModules.Tensor.sheafTensor_additive
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
  TauCeti.SheafOfModules.monoidalPreadditive
  schemeULiftModuleEquiv_functor_additive

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The comparison of pullbacks of complexes carries the tensor comparison of the termwise pullback
on the Zariski sites to that of the pullback on the universe-lifted schemes. -/
theorem zariskiULiftPullbackIso_tensorComplex {X S : Scheme.{u}} (f : X ⟶ S)
    (P Q : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
    letI : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).IsLeftAdjoint :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).isLeftAdjoint
    letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
      inferInstanceAs
        ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
      u + 1, u + 1} (schemeULift X).sheaf N
    squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
      (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom (P ⊗ Q) ≫
        ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.OplaxMonoidal.δ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) P Q) =
      ((Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (zariskiULiftTotalIso S P Q).hom ≫
        Functor.OplaxMonoidal.δ ((Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom).mapHomologicalComplex
            (ComplexShape.up ℤ))
          (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
        HomologicalComplex.mapBifunctorMap (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
      (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom P)
          (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom)
      (c := ComplexShape.up ℤ) (schemeULiftPullbackIso f).hom Q)
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
              (schemeULift X).sheaf) (ComplexShape.up ℤ) ≫
        (zariskiULiftTotalIso X (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          (((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)).inv := by
  let _ := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ := CategoryTheory.Sheaf.modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  let _ : (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).IsLeftAdjoint :=
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).isLeftAdjoint
  let _ : (Stacks.RingedSpaceModuleAdjunction.modulePullback (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs
      ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
  refine app_comp_delta_of_summands S X (schemeULiftMap f).toLRSHom.toShHom (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (schemeULiftPullbackIso f)
    P Q (Functor.LaxMonoidal.μ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) P Q) (Functor.OplaxMonoidal.δ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) P Q)
    (Functor.Monoidal.μ_δ ((CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex (ComplexShape.up ℤ)) P Q) fun p q n h => ?_
  have hD := Stacks.CategoryTheory.Functor.ι_mu_mapHomologicalComplex
    (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (c := ComplexShape.up ℤ) P Q p q n h
  have hmap := (congrArg (schemeULiftModuleEquiv X).functor.map hD).trans
    ((schemeULiftModuleEquiv X).functor.map_comp _ _)
  have hnat := (schemeULiftPullbackIso f).hom.naturality
    (HomologicalComplex.ιTensorObj P Q p q n h)
  have htensor := schemeULiftPullbackIso_tensor f (P.X p) (Q.X q)
  have hδμ : (schemeULiftModuleEquiv X).functor.map
        (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
          (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).leftAdjointOplaxMonoidal (P.X p) (Q.X q)) ≫
      (schemeULiftModuleEquiv X).functor.map
        (Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (P.X p) (Q.X q)) = 𝟙 _ :=
    (((schemeULiftModuleEquiv X).functor.map_comp _ _).symm.trans
      (congrArg (schemeULiftModuleEquiv X).functor.map
        (CategoryTheory.Sheaf.leftAdjoint_δ_comp_modulePullbackMonoidal_μ (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
          (P.X p) (Q.X q)))).trans ((schemeULiftModuleEquiv X).functor.map_id _)
  refine (congrArg (fun t => _ ≫ _ ≫ t) hmap).trans (Eq.trans ?_
    (((Stacks.StacksDraft.KFlat.modulePullback (schemeULiftMap f).toLRSHom.toShHom).map_comp_assoc _ _ _).trans
      (congrArg (_ ≫ ·) hnat)).symm)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  exact comp_cancel_of_comp_eq htensor hδμ

end HodgeAtoms.SchemeEtaleZariski

end

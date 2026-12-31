module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] schemeULiftModuleEquiv schemeULiftModuleEquiv_comp_modulePushforward_iso
  zariskiLiftedRingedToposMorphism CategoryTheory.Sheaf.modulePullback
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction CategoryTheory.Sheaf.moduleDirectImage in
theorem schemeULiftPullbackIso_homEquiv {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        (schemeULiftMap f).toLRSHom.toShHom).homEquiv _ _ ((schemeULiftPullbackIso f).hom.app M) =
      (schemeULiftModuleEquiv S).functor.map ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M) ≫
        (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
          ((CategoryTheory.Sheaf.modulePullback.{u + 1}
          _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M) := by
  let adj := Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
    (schemeULiftMap f).toLRSHom.toShHom
  let N := (CategoryTheory.Sheaf.modulePullback.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M
  let k :=
    (schemeULiftModuleEquiv S).functor.map ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M) ≫
      (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app N
  have h : (schemeULiftPullbackIso f).hom.app M =
      (adj.homEquiv ((schemeULiftModuleEquiv S).functor.obj M)
        ((schemeULiftModuleEquiv X).functor.obj N)).symm k := by
    rfl
  rw [h]
  exact Equiv.apply_symm_apply _ k

end HodgeAtoms.SchemeEtaleZariski

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.zariski_direct_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.pushforward_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
import StacksFrontier.AlgebraicGeometry.Spaces.AdicFiniteAlgebraization.TransposeCompatible

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism f
set_option quotPrecheck false in
local notation "D[" f "]" => CategoryTheory.Sheaf.moduleDirectImage Z[f]
set_option quotPrecheck false in
local notation "E[" X "]" => (schemeULiftModuleEquiv X).functor
set_option quotPrecheck false in
local notation "P[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePushforward (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "L[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullback (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "Adj[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "J[" f "]" => modulePullbackDirectImageAdjunction.{u + 1} _ _ Z[f]
set_option quotPrecheck false in
local notation "I[" f "]" => (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv

theorem schemeULiftPushforward_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)))
    (Y : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} A).1)) :
    I[a ≫ b].app Y ≫
      eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
        P[m].obj (E[A].obj Y)) (schemeULiftMap_comp a b)) =
    E[C].map ((moduleDirectImageTwoIso z).inv.app Y ≫
      (moduleDirectImageCompIso Z[b] Z[a]).inv.app Y) ≫
      I[b].app (D[a].obj Y) ≫ P[schemeULiftMap b].map (I[a].app Y) := by
  refine Stacks.SheafOfModules.hom_ext_of_val_app_heq ?_
  intro U t
  have hleft : HEq (((I[a ≫ b].app Y ≫
      eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
        P[m].obj (E[A].obj Y)) (schemeULiftMap_comp a b))).val.app U) t) t :=
    (Stacks.SheafOfModules.comp_eqToHom_val_app_heq
      (I[a ≫ b].app Y)
      (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
        P[m].obj (E[A].obj Y)) (schemeULiftMap_comp a b)) U t).trans
      (schemeULiftPushforward_inv_heq (a ≫ b) Y U t)
  have hright : HEq (((E[C].map ((moduleDirectImageTwoIso z).inv.app Y ≫
      (moduleDirectImageCompIso Z[b] Z[a]).inv.app Y) ≫
      I[b].app (D[a].obj Y) ≫ P[schemeULiftMap b].map (I[a].app Y)).val.app U) t) t := by
    refine (schemeULiftPushforward_inv_heq a Y
      ((Opens.map (schemeULiftMap b).base).op.obj U) _).trans
        ((schemeULiftPushforward_inv_heq b (D[a].obj Y) U _).trans ?_)
    exact heq_of_eq (zariskiDirectTriangle_apply a b z Y ((schemeOpensEquiv C).functor.op.obj U) t)
  exact hleft.trans hright.symm

end HodgeAtoms.SchemeEtaleZariski

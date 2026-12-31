module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.adjoint_triangle_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.adjoint_triangle_pasting_eq_to_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.direct_triangle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.pullback_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.native_triangle_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_triangle_unit

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism f

set_option quotPrecheck false in
local notation "E[" X "]" => (schemeULiftModuleEquiv X).functor
set_option quotPrecheck false in
local notation "P[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePushforward (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "L[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullback (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "Adj[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "J[" f "]" => modulePullbackDirectImageAdjunction _ _ Z[f]
set_option quotPrecheck false in
local notation "I[" f "]" => (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv

theorem schemeULiftPullbackIso_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)))
    (X : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) :
    ((Stacks.DerivedPullback.Composition.modulePullbackComp (schemeULiftMap a).toLRSHom.toShHom
        (schemeULiftMap b).toLRSHom.toShHom).hom.app (E[C].obj X) ≫
      (eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
          L[m].obj (E[C].obj X)) (schemeULiftMap_comp a b).symm) :
        L[schemeULiftMap a ≫ schemeULiftMap b].obj (E[C].obj X) ⟶
          L[schemeULiftMap (a ≫ b)].obj (E[C].obj X))) ≫
      (schemeULiftPullbackIso (a ≫ b)).hom.app X ≫
        E[A].map ((modulePullbackTwoIso z).hom.app X ≫ (modulePullbackCompIso Z[b] Z[a]).hom.app X) =
    L[schemeULiftMap a].map ((schemeULiftPullbackIso b).hom.app X) ≫
      (schemeULiftPullbackIso a).hom.app ((modulePullback.{u + 1} _ _ Z[b]).obj X) := by
  have h := schemeULiftMap_comp a b
  have e : P[schemeULiftMap (a ≫ b)] =
      (P[schemeULiftMap a] ⋙ P[schemeULiftMap b]) :=
    (congrArg (fun m : schemeULift A ⟶ schemeULift C => P[m]) h).trans rfl
  refine adjointTrianglePasting_eqToHom
    (L := CategoryTheory.Sheaf.modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b))
    (M := CategoryTheory.Sheaf.modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a))
    (N := CategoryTheory.Sheaf.modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)))
    (R := CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} b))
    (S := CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} a))
    (T := CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)))
    (L' := L[schemeULiftMap b]) (M' := L[schemeULiftMap a])
    (N' := L[schemeULiftMap (a ≫ b)])
    (R' := P[schemeULiftMap b]) (S' := P[schemeULiftMap a])
    (T' := P[schemeULiftMap (a ≫ b)])
    E[C] E[B] E[A] J[b] J[a] J[a ≫ b]
    Adj[schemeULiftMap b] Adj[schemeULiftMap a] Adj[schemeULiftMap (a ≫ b)]
    I[b] I[a] I[a ≫ b]
    ((moduleDirectImageTwoIso z).inv ≫
      (moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).inv)
    e X
    ((Stacks.DerivedPullback.Composition.modulePullbackComp (schemeULiftMap a).toLRSHom.toShHom
        (schemeULiftMap b).toLRSHom.toShHom).hom.app (E[C].obj X) ≫
      (eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
          L[m].obj (E[C].obj X)) (schemeULiftMap_comp a b).symm) :
        L[schemeULiftMap a ≫ schemeULiftMap b].obj (E[C].obj X) ⟶
          L[schemeULiftMap (a ≫ b)].obj (E[C].obj X)))
    ((modulePullbackTwoIso z).hom.app X ≫
      (modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).hom.app X)
    ((schemeULiftPullbackIso b).hom.app X)
    ((schemeULiftPullbackIso a).hom.app
      ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).obj X))
    ((schemeULiftPullbackIso (a ≫ b)).hom.app X)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact schemeULiftPullbackIso_homEquiv b X
  · exact schemeULiftPullbackIso_homEquiv a _
  · exact schemeULiftPullbackIso_homEquiv (a ≫ b) X
  · rw [nativeTriangle_unit _ _ _ (schemeULiftMap_comp a b) (E[C].obj X)]
  · exact liftedTriangle_unit a b z X
  · intro Y
    have hq := schemeULiftPushforward_comp a b z Y
    rw [NatTrans.comp_app]
    rw [← hq]

end HodgeAtoms.SchemeEtaleZariski

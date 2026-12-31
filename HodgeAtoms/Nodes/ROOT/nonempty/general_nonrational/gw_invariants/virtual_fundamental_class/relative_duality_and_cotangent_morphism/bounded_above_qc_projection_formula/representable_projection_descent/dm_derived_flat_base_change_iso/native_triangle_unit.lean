module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
import StacksFrontier.CategoryTheory.Adjunction.UnitCharacterizedTransport

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism.{u, u + 1} f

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

theorem nativeTriangle_unit {A B C : Scheme.{u + 1}} (a : A ⟶ B) (b : B ⟶ C)
    (r : A ⟶ C) (h : r = a ≫ b) (X : C.Modules) :
    Adj[b].homEquiv _ _ (Adj[a].homEquiv _ _
      (@CategoryStruct.comp (Stacks.RingedSpaceModuleAdjunction.ModuleSheaves A.toRingedSpace)
        (inferInstance : CategoryStruct
          (Stacks.RingedSpaceModuleAdjunction.ModuleSheaves A.toRingedSpace))
        _ ((Stacks.RingedSpaceModuleAdjunction.modulePullback.{u + 1}
          (a ≫ b).toLRSHom.toShHom).obj X) _
        ((Stacks.DerivedPullback.Composition.modulePullbackComp a.toLRSHom.toShHom
          b.toLRSHom.toShHom).hom.app X)
        (eqToHom (congrArg (fun m : A ⟶ C =>
          (Stacks.RingedSpaceModuleAdjunction.modulePullback.{u + 1} m.toLRSHom.toShHom).obj X)
            h.symm)))) =
      Adj[r].unit.app X ≫
        eqToHom (congrArg (fun m : A ⟶ C => P[m].obj (L[r].obj X)) h) := by
  subst r
  have h := Stacks.CategoryTheory.Adjunction.unit_comp_map_leftAdjointCompIso_hom
    Adj[b] Adj[a] Adj[a ≫ b]
    (Stacks.RingedSpaceModuleAdjunction.modulePushforwardComp a.toLRSHom.toShHom b.toLRSHom.toShHom) X
  rw [Stacks.RingedSpaceModuleAdjunction.modulePushforwardComp_inv_app] at h
  rw [eqToHom_refl, Category.comp_id]
  exact h

end HodgeAtoms.SchemeEtaleZariski

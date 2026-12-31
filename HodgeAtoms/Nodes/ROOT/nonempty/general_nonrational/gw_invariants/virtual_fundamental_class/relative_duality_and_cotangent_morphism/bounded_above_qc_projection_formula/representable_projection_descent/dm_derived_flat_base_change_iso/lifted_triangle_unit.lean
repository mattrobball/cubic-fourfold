module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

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

theorem liftedTriangle_unit {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (z : RingedToposMorphism.Iso (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)))
    (X : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) :
    let Y := (modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).obj X
    let T := (modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).obj Y
    (modulePullbackDirectImageAdjunction.{u + 1} _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).unit.app X ≫
        (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).map
        ((modulePullbackTwoIso z).hom.app X ≫ (modulePullbackCompIso
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).hom.app X) ≫
      (moduleDirectImageTwoIso z).inv.app T ≫ (moduleDirectImageCompIso
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).inv.app T =
    (modulePullbackDirectImageAdjunction.{u + 1} _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).unit.app X ≫
        (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).map
      ((modulePullbackDirectImageAdjunction.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).unit.app Y) := by
  intro Y T
  have hn := (moduleDirectImageTwoIso z).inv.naturality
    ((modulePullbackCompIso Z[b] Z[a]).hom.app X)
  change (moduleDirectImage Z[a ≫ b]).map _ ≫ (moduleDirectImageTwoIso z).inv.app T =
    (moduleDirectImageTwoIso z).inv.app _ ≫ (moduleDirectImage (Z[b].comp Z[a])).map _ at hn
  rw [Functor.map_comp, Category.assoc, ← Category.assoc _ ((moduleDirectImageTwoIso z).inv.app T),
    hn, Category.assoc]
  calc
    _ = (J[a ≫ b].unit.app X ≫ (moduleDirectImage Z[a ≫ b]).map
        ((modulePullbackTwoIso z).hom.app X) ≫ (moduleDirectImageTwoIso z).inv.app
          ((modulePullback _ _ (Z[b].comp Z[a])).obj X)) ≫
        (moduleDirectImage (Z[b].comp Z[a])).map ((modulePullbackCompIso Z[b] Z[a]).hom.app X) ≫
          (moduleDirectImageCompIso Z[b] Z[a]).inv.app T := by
      simp only [Category.assoc]
    _ = _ := by
      rw [HodgeAtoms.Stack.modulePullbackTwoIso_unit_pub z X,
        HodgeAtoms.Stack.modulePullbackCompIso_unit_pub Z[b] Z[a] X]

end HodgeAtoms.SchemeEtaleZariski

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- The evaluation of the adjoint map respects the square comparison: the
right-hand side of the mate equality simplifies through naturality of the
square comparison and the counit. -/
theorem dmLiftEdgeCompatible_rhsEval
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (M : DifferentialStackModules P) :
    let w := schemeStack_isDeligneMumford W
    let F := dmModulePullback c hZ hP
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let V := dmModulePullback u hZ w
    let D := twoFibreProductStack c u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
    let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    let δ := dmModuleSquareOfCell c d u q (twoFibreProductComm c u) hZ hP w hD
    ∀ (N : DifferentialStackModules Z) (j : F.obj N ⟶ M),
      (dmModulePullback q w hD).map
          ((dmModulePullbackComp l c w hP hZ).hom.app N ≫
            V.map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
          δ.inv.app (G.obj M) ≫
          (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
        (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
          δ.inv.app N ≫ (dmModulePullback d hP hD).map j := by
  intro w F u G V D hD d q δ N j
  have hnat := δ.inv.naturality ((dmModulePullbackAdj c hZ hP).homEquiv N M j)
  simp (config := {zeta := false}) only [Functor.comp_map] at hnat
  have hhc : (dmModulePullback c hZ hP).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j) ≫
      (dmModulePullbackAdj c hZ hP).counit.app M = j :=
    (Adjunction.homEquiv_counit (dmModulePullbackAdj c hZ hP) N M
      ((dmModulePullbackAdj c hZ hP).homEquiv N M j)).symm.trans (Equiv.symm_apply_apply _ _)
  calc (dmModulePullback q w hD).map
          ((dmModulePullbackComp l c w hP hZ).hom.app N ≫
            (dmModulePullback u hZ w).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
          δ.inv.app (G.obj M) ≫
          (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M)
      = (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
          (dmModulePullback q w hD).map
            ((dmModulePullback u hZ w).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
          δ.inv.app (G.obj M) ≫
          (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) := by
        rw [Functor.map_comp, Category.assoc]
    _ = (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
          δ.inv.app N ≫
          (dmModulePullback d hP hD).map
            ((dmModulePullback c hZ hP).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
          (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) := by
        rw [← Category.assoc
          ((dmModulePullback q w hD).map
            ((dmModulePullback u hZ w).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)))
          (δ.inv.app (G.obj M))
          ((dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M)),
          hnat, Category.assoc]
    _ = (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
          δ.inv.app N ≫ (dmModulePullback d hP hD).map j := by
        rw [← Functor.map_comp, hhc]

end HodgeAtoms

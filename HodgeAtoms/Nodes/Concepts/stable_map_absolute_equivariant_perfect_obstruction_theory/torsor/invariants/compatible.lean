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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.compatible.paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.compatible.rhs_eval
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.compatible.lift_edge_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.compatible.compare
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
/-- The local extension recovers the adjoint of any map respecting
the kernel pair, after restriction to the chart. -/
theorem dmLiftEdgeCompatible
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    ∀ t : S.obj M ⟶ V.obj (G.obj M), DmIsLiftEdgeExtension c hP hZ l M e t →
    ∀ (N : DifferentialStackModules Z) (j : F.obj N ⟶ M),
       L.map j ≫ e.hom = θ.hom.app N ≫ U.map j →
       S.map j ≫ t = (dmModulePullbackComp l c w hP hZ).hom.app N ≫
         V.map ((dmModulePullbackAdj c hZ hP).homEquiv N M j) := by
  intro R hR a b F L U θ e w u G S V t ht N j hj
  let D := twoFibreProductStack c u
  let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
  let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
  let q : StackInGroupoids.Hom D (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
  let δ := dmModuleSquareOfCell c d u q (twoFibreProductComm c u) hZ hP w hD
  let edgeCell := (twoFibreProductComm c u) ≪≫
    (associator (B := SchPseudofunctor.{0}) q l c).symm
  let i : StackInGroupoids.Hom D R :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} c c d (q.vcomp l) edgeCell
  let ha : i.vcomp a = d := twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) edgeCell
  let hb : i.vcomp b = q.vcomp l := twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) edgeCell
  have ht' : (dmModulePullback q w hD).map t ≫ δ.inv.app (G.obj M) ≫
      (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
      (dmModuleLiftEdge c hP hZ l M e).hom :=
    (DmIsLiftEdgeExtension_iff c hP hZ l M e t).mp ht
  have hLHS : (dmModulePullback q w hD).map ((dmModulePullback l hP w).map j ≫ t) ≫
        δ.inv.app (G.obj M) ≫
        (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
      (dmModulePullback q w hD).map ((dmModulePullback l hP w).map j) ≫
        (dmModuleLiftEdge c hP hZ l M e).hom := by
    rw [Functor.map_comp]
    simp (config := {zeta := false}) only [Category.assoc, ht']
  have hbij : Function.Bijective (fun t' : S.obj (F.obj N) ⟶ V.obj (G.obj M) =>
      (dmModulePullback q w hD).map t' ≫ δ.inv.app (G.obj M) ≫
        (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M)) :=
    dmModuleMateEvaluation c u hP hZ w hc he M (S.obj (F.obj N))
  have hRHS : (dmModulePullback q w hD).map
        ((dmModulePullbackComp l c w hP hZ).hom.app N ≫
          (dmModulePullback u hZ w).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
        δ.inv.app (G.obj M) ≫
        (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
      (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
        δ.inv.app N ≫ (dmModulePullback d hP hD).map j :=
    dmLiftEdgeCompatible_rhsEval c hP hZ l M N j
  have hS4 : (dmModulePullback q w hD).map ((dmModulePullback l hP w).map j) ≫
        (dmModuleLiftEdge c hP hZ l M e).hom =
      (dmModulePullbackComp q l hD w hP).hom.app (F.obj N) ≫
      (dmModulePullbackCongr hP hD hb.symm).hom.app (F.obj N) ≫
      (dmModulePullbackComp i b hD hR hP).inv.app (F.obj N) ≫
      (dmModulePullback i hR hD).map (θ.inv.app N) ≫
      (dmModulePullbackComp i a hD hR hP).hom.app (F.obj N) ≫
      (dmModulePullbackCongr hP hD ha).hom.app (F.obj N) ≫
      (dmModulePullback d hP hD).map j :=
    dmLiftEdgeCompatible_liftEdgeMap c hP hZ l M e N j hj
  have hh := dmModuleSquarePaste hP hZ hR w hD c a b l i q d (twoFibreProductComm c c)
    (twoFibreProductComm c u) ha hb (dmLiftEdgeCompatible_pasteCell c hP hZ l) N
  apply hbij.injective
  show (dmModulePullback q w hD).map ((dmModulePullback l hP w).map j ≫ t) ≫
        δ.inv.app (G.obj M) ≫
        (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
      (dmModulePullback q w hD).map
        ((dmModulePullbackComp l c w hP hZ).hom.app N ≫
          (dmModulePullback u hZ w).map ((dmModulePullbackAdj c hZ hP).homEquiv N M j)) ≫
        δ.inv.app (G.obj M) ≫
        (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M)
  rw [hLHS, hRHS, hS4]
  exact (reassoc_of% hh) _

end HodgeAtoms

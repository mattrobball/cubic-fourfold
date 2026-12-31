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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Projection equalities for a lift to a fibre product respect its defining cell. -/
theorem twoFiberProduct_lift_cell
    {P W Z D : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (u : StackInGroupoids.Hom W Z) (d : StackInGroupoids.Hom D P) (q : StackInGroupoids.Hom D W)
    (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp u)) :
    let T := twoFibreProductStack c u
    let a : StackInGroupoids.Hom T P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let b : StackInGroupoids.Hom T W := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    let g : StackInGroupoids.Hom D T := TauCeti.Stack.twoFiberProduct.lift.{1,0} c u d q z
    let hd : d = g.vcomp a := (twoFiberProduct_lift_comp_fst_eq d q z).symm
    let hq : q = g.vcomp b := (twoFiberProduct_lift_comp_snd_eq d q z).symm
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hd) c ≪≫
      (associator (B := SchPseudofunctor.{0}) g a c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g (twoFibreProductComm c u) ≪≫
      (associator (B := SchPseudofunctor.{0}) g b u).symm =
      z ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hq) u := by
  intro T a b g hd hq
  rw [whiskerRightIso_eqToIso, whiskerRightIso_eqToIso]
  apply schIso_ext
  intro V x
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, comp_strongTrans_app,
    eqToHom_strongTrans_app,
    bicategory_associator_hom_app]
  change 𝟙 _ ≫ 𝟙 _ ≫ ((z.hom.as.app V).toNatTrans.app x) ≫ 𝟙 _ =
    ((z.hom.as.app V).toNatTrans.app x) ≫ 𝟙 _
  simp

end HodgeAtoms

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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.congr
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
/-- Three pullbacks may be compared by either association after identifying the composite maps. -/
theorem dmPullbackTriple_eq {P R T D : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (b : StackInGroupoids.Hom R P) (i : StackInGroupoids.Hom T R) (g : StackInGroupoids.Hom D T)
    (y : StackInGroupoids.Hom T P) (hy : y = i.vcomp b)
    (M : DifferentialStackModules P) :
    ∀ h : g.vcomp y = (g.vcomp i).vcomp b,
      (dmModulePullbackCongr hP hD h).hom.app M ≫ (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) =
      (dmModulePullbackComp g y hD hT hP).inv.app M ≫ (dmModulePullback g hT hD).map
        ((dmModulePullbackCongr hP hT hy).hom.app M ≫ (dmModulePullbackComp i b hT hR hP).inv.app M) := by
  subst y
  refine fun h => ?_
  have hr : dmModulePullbackCongr hP hT (rfl : i.vcomp b = i.vcomp b) = Iso.refl _ :=
    dmModulePullbackCongr_def hP hT rfl
  rw [hr, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  have hs := dmModulePullbackCongr_eq_etaleIso hP hD
    (Pseudofunctor.StrongTrans.associator g i b) h (strongTrans_associator_eq g i b)
  rw [hs, Iso.symm_hom, dmModulePullbackComp_inv_associator, Iso.inv_hom_id_app_assoc]

end HodgeAtoms

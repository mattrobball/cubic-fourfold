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
/-- Precomposing the graph of a lifted point preserves the comparison over the base. -/
theorem dmLiftEdge_paste {P W R T D Z : StackInGroupoids.{0}}
    (c : StackInGroupoids.Hom P Z)
    (a b : StackInGroupoids.Hom R P) (l : StackInGroupoids.Hom W P)
    (d : StackInGroupoids.Hom T P) (q : StackInGroupoids.Hom T W)
    (i : StackInGroupoids.Hom T R) (g : StackInGroupoids.Hom D T)
    (ha : d = i.vcomp a) (hb : q.vcomp l = i.vcomp b)
    (pa : g.vcomp d = (g.vcomp i).vcomp a)
    (pb : (g.vcomp q).vcomp l = (g.vcomp i).vcomp b)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := T.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp (l.vcomp c))) :
    let z' := (associator (B := SchPseudofunctor.{0}) g d c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g z ≪≫
      (associator (B := SchPseudofunctor.{0}) g q (l.vcomp c)).symm
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso ha) c ≪≫
      (associator (B := SchPseudofunctor.{0}) i a c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) i χ ≪≫
      (associator (B := SchPseudofunctor.{0}) i b c).symm =
      (z ≪≫ (associator (B := SchPseudofunctor.{0}) q l c).symm) ≪≫
        whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hb) c →
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso pa) c ≪≫
      (associator (B := SchPseudofunctor.{0}) (g.vcomp i) a c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) (g.vcomp i) χ ≪≫
      (associator (B := SchPseudofunctor.{0}) (g.vcomp i) b c).symm =
      (z' ≪≫ (associator (B := SchPseudofunctor.{0}) (g.vcomp q) l c).symm) ≪≫
        whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso pb) c := by
  refine fun h => ?_
  apply schIso_ext
  intro V x
  have hc := congrArg (fun θ => ((θ.hom.as.app V).toNatTrans).app
    ((g.app V).toFunctor.obj x)) h
  have hχ : ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (g.vcomp i) χ).hom.as.app V).toNatTrans.app x =
      ((χ.hom.as.app V).toNatTrans).app
        ((i.app V).toFunctor.obj ((g.app V).toFunctor.obj x)) := rfl
  have hz : ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        g z).hom.as.app V).toNatTrans.app x =
      ((z.hom.as.app V).toNatTrans).app ((g.app V).toFunctor.obj x) := rfl
  have hχ' : ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        i χ).hom.as.app V).toNatTrans.app ((g.app V).toFunctor.obj x) =
      ((χ.hom.as.app V).toNatTrans).app
        ((i.app V).toFunctor.obj ((g.app V).toFunctor.obj x)) := rfl
  simp only [whiskerRightIso_eqToIso] at hc ⊢
  simp only [Iso.trans_hom, eqToIso.hom, comp_strongTrans_app,
    eqToHom_strongTrans_app, bicategory_associator_hom_app,
    bicategory_associator_inv_app] at hc ⊢
  rw [hχ, hz]
  rw [hχ'] at hc
  erw [Category.comp_id] at hc
  erw [Category.comp_id] at hc
  erw [Category.id_comp] at hc
  erw [Category.id_comp]
  erw [Category.comp_id]
  erw [Category.comp_id]
  erw [Category.comp_id]
  erw [Category.id_comp]
  exact hc

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.maplaw

public section
universe u
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory

/-- The action cocycle in the target category of a functor on triple-domain modules. -/
theorem transitionActionMap
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M)
    (hcocycle : twoTermCocycleLaw S G hX action hProd hTriple lin) 
    {C : Type*} [Category* C] (F : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (tripDom (G := G) toBase).toSchPseudofunctor)) ⥤ C) :
    (F.map ((dmModulePullbackComp action.mulWhisker action.smul hTriple hProd hX).inv.app M ≫ (dmModulePullback action.mulWhisker hProd hTriple).map lin.inv ≫ (dmModulePullbackComp action.mulWhisker (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hTriple hProd hX).hom.app M)) ≫ (F.map (eqToHom (congrArg (fun f => (dmModulePullback f hX hTriple).obj M) (action.mulWhisker_snd.trans action.faceDrop_snd.symm)))) = (F.map (eqToHom (congrArg (fun f => (dmModulePullback f hX hTriple).obj M) action.mul_smul))) ≫ (F.map ((dmModulePullbackComp (action.assoc.vcomp action.actWhisker) action.smul hTriple hProd hX).inv.app M ≫ (dmModulePullback (action.assoc.vcomp action.actWhisker) hProd hTriple).map lin.inv ≫ (dmModulePullbackComp (action.assoc.vcomp action.actWhisker) (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hTriple hProd hX).hom.app M)) ≫ (F.map (eqToHom (congrArg (fun f => (dmModulePullback f hX hTriple).obj M) (equivariantLinearization_hbq S G action)))) ≫ (F.map ((dmModulePullbackComp action.faceDrop action.smul hTriple hProd hX).inv.app M ≫ (dmModulePullback action.faceDrop hProd hTriple).map lin.inv ≫ (dmModulePullbackComp action.faceDrop (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hTriple hProd hX).hom.app M)) := by
  exact transitionMapLaw F (twoTermCocycleLaw_expanded S G hX action hProd hTriple lin hcocycle)
end HodgeAtoms

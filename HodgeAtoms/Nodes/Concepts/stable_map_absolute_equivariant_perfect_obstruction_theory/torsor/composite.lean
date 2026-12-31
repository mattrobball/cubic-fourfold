module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cocycle_edge
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.transition_path
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.transition_compare
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.actionmap
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
/-- Compare the multiplication edge with the action cocycle at the last vertex. -/
theorem dmTransitionComposite {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (h₂ : j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) =
      k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c))
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅
        τ ≫ (act.assoc.vcomp act.actWhisker))
    (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.mulWhisker) :
    ∀ (_R3 : (squarePullbackMap hP hX hD ht p ((act.assoc.vcomp act.actWhisker).vcomp act.smul) (j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ej) (𝟙 _)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₂)) ≫ (squarePullbackMap hP hX hD ht p (act.mulWhisker.vcomp act.smul) (k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ek) (𝟙 _)) ≫ ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) act.mul_smul)))),
      (squarePullbackMap hP hX hD ht p ((act.assoc.vcomp act.actWhisker).vcomp act.smul) (j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ej) (𝟙 _)) ≫
        ((dmModulePullback τ ht hD).map ((dmModulePullbackComp (act.assoc.vcomp act.actWhisker) act.smul ht hGX hX).inv.app M ≫ (dmModulePullback (act.assoc.vcomp act.actWhisker) hGX ht).map l.lin.inv ≫ (dmModulePullbackComp (act.assoc.vcomp act.actWhisker) (groupSchemeActionProjectionPseudofunctor G X) ht hGX hX).hom.app M)) ≫
        ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) (equivariantLinearization_hbq S G act)))) ≫
        ((dmModulePullback τ ht hD).map ((dmModulePullbackComp act.faceDrop act.smul ht hGX hX).inv.app M ≫ (dmModulePullback act.faceDrop hGX ht).map l.lin.inv ≫ (dmModulePullbackComp act.faceDrop (groupSchemeActionProjectionPseudofunctor G X) ht hGX hX).hom.app M)) =
      (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₂)) ≫
        ((dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback k (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫
        (squarePullbackMap hP hX hD ht p (act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G X)) (k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ek) (𝟙 _)) ≫
        ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) (act.mulWhisker_snd.trans act.faceDrop_snd.symm)))) := by
  intro R3
  exact transitionPairCompare
    (dmModuleTransition_path c p act O hX hP hZ hGX M l hD τ k act.mulWhisker ek) R3
    (transitionActionMap S G hX act hGX ht l.lin l.cocycle (dmModulePullback τ ht hD))
end HodgeAtoms

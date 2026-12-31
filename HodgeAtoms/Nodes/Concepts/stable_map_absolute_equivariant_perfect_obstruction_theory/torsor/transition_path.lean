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

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.transition_assoc

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory

/-- A single conjugated edge intertwines the two square identifications. -/
theorem dmModuleTransition_path {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    ((dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
            hX hP hGX hR M l.lin).inv ≫
        (dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫
        squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
          (pasteSquareCells O.before e) (𝟙 _) =
      squarePullbackMap hP hX hD ht p (f.vcomp act.smul) (w.vcomp b) τ
          (pasteSquareCells O.afterAction e) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          ((dmModulePullbackComp f act.smul ht hGX hX).inv.app M ≫
            (dmModulePullback f hGX ht).map l.lin.inv ≫
            (dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  exact transitionEdge_assoc (dmModuleTransition_edge c p act O hX hP hZ hGX M l hD τ w f e)
end HodgeAtoms

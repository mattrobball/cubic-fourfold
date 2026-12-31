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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.transition_cancel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.pair
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.composite
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory

/-- The kernel-pair cocycle identity on a composable triple, assembled from
the three edge identities, the three vertex comparisons, and the action
cocycle law on the triple domain. -/
theorem dmModuleTransition_cocycle_aux {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (h₀ : i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) =
      k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
    (h₁ : i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) =
      j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
    (h₂ : j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) =
      k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c))
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.faceDrop)
    (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅
        τ ≫ (act.assoc.vcomp act.actWhisker))
    (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.mulWhisker) :
    ∀ (_R1 : (squarePullbackMap hP hX hD ht p (act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G X)) (i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ei) (𝟙 _)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₀)) ≫ (squarePullbackMap hP hX hD ht p (act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G X)) (k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ek) (𝟙 _)) ≫ ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) (act.mulWhisker_snd.trans act.faceDrop_snd.symm)))))
      (_R2 : (squarePullbackMap hP hX hD ht p (act.faceDrop.vcomp act.smul) (i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ei) (𝟙 _)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₁)) ≫ (squarePullbackMap hP hX hD ht p ((act.assoc.vcomp act.actWhisker).vcomp (groupSchemeActionProjectionPseudofunctor G X)) (j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ej) (𝟙 _)) ≫ ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) (equivariantLinearization_hbq S G act)))))
      (_R3 : (squarePullbackMap hP hX hD ht p ((act.assoc.vcomp act.actWhisker).vcomp act.smul) (j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ej) (𝟙 _)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₂)) ≫ (squarePullbackMap hP hX hD ht p (act.mulWhisker.vcomp act.smul) (k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ (pasteSquareCells O.afterAction ek) (𝟙 _)) ≫ ((dmModulePullback τ ht hD).map (eqToHom (congrArg (fun f => (dmModulePullback f hX ht).obj M) act.mul_smul)))),
      ((dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback j (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫ (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₁.symm)) ≫ ((dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback i (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫ (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₀)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₂)) ≫ ((dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback k (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) := by
  intro R1 R2 R3
  have : IsIso (squarePullbackMap (M := M) hP hX hD ht p (act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G X)) (k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ek) (𝟙 _)) :=
    isIso_squarePullbackMap (M := M) hP hX hD ht p (act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G X)) (k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ (pasteSquareCells O.before ek) (𝟙 _)
  exact dmTransitionVertexCancel R1
    (dmTransitionPair c p act O hX hP hZ hGX M l hD i j h₁ τ ei ej R2)
    (dmTransitionComposite c p act O hX hP hZ hGX M l hD j k h₂ τ ej ek R3)
end HodgeAtoms

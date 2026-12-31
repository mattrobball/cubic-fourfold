module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

theorem dmModulePullback_def
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    dmModulePullback g hZ hY =
      Sheaf.modulePullback
        (structureSheafCommRing Z.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hZ hY) := by
  unfold dmModulePullback
  rfl

theorem dmModulePullbackCongr_def
    {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g') :
    dmModulePullbackCongr hZ hY h =
      eqToIso (congrArg (fun k => dmModulePullback k hZ hY) h) := by
  rfl

theorem dmModulePullbackCongr_hom_app
    {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))) :
    (dmModulePullbackCongr hZ hY h).hom.app M =
      eqToHom (congrArg (fun k => (dmModulePullback k hZ hY).obj M) h) := by
  subst h
  rw [dmModulePullbackCongr_def]
  simp

theorem twoTermCocycleFromRa_def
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
      (dmModulePullback action.smul hX hProd).obj M) :
    let a := action.smul
    let q := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩
    let r := action.faceDrop
    twoTermCocycleFromRa S G hX action hProd hTriple lin =
      (dmModulePullbackComp r a hTriple hProd hX).inv.app M ≫
        (dmModulePullback r hProd hTriple).map lin.inv ≫
        (dmModulePullbackComp r q hTriple hProd hX).hom.app M := by
  rfl

end HodgeAtoms

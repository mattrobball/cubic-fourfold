module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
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

/-- The lifted edge is the composite of the comparison from the chart lift,
the inverse kernel-pair identification pulled to the fibre product, and the
comparison to the other projection. -/
theorem dmModuleLiftEdge_hom
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let D := twoFibreProductStack c u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
    let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    let edgeCell := (twoFibreProductComm c u) ≪≫
      (associator (B := SchPseudofunctor.{0}) q l c).symm
    let i : StackInGroupoids.Hom D R :=
      TauCeti.Stack.twoFiberProduct.lift.{1,0} c c d (q.vcomp l) edgeCell
    (dmModuleLiftEdge c hP hZ l M e).hom =
      (dmModulePullbackComp q l hD w hP).hom.app M ≫
      (dmModulePullbackCongr hP hD
        (twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) edgeCell).symm).hom.app M ≫
      (dmModulePullbackComp i b hD hR hP).inv.app M ≫
      (dmModulePullback i hR hD).map e.inv ≫
      (dmModulePullbackComp i a hD hR hP).hom.app M ≫
      (dmModulePullbackCongr hP hD
        (twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) edgeCell)).hom.app M := by
  intro R hR a b L U e w u D hD d q edgeCell i
  rfl

end HodgeAtoms

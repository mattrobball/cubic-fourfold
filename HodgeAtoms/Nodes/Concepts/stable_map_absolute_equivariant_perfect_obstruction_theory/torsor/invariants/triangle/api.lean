module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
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
/-- Two transports to a common point are related by the kernel-pair
isomorphism, with the specified changes of pullback order. -/
theorem dmKernelTriangle
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    ∀ e : L.obj M ≅ U.obj M,
    dmModuleKernelCocycle c hP hZ M e →
    ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
      (i : StackInGroupoids.Hom D R) (y : StackInGroupoids.Hom D P)
      (za : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
        (G := Z.toSchPseudofunctor)) ((i.vcomp a).vcomp c) (y.vcomp c))
      (zb : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
        (G := Z.toSchPseudofunctor)) ((i.vcomp b).vcomp c) (y.vcomp c))
      {N : DifferentialStackModules D}
      (r : N ⟶ (dmModulePullback y hP hD).obj M)
      (va : N ⟶ (dmModulePullback (i.vcomp a) hP hD).obj M)
      (vb : N ⟶ (dmModulePullback (i.vcomp b) hP hD).obj M),
    let cell := (associator (B := SchPseudofunctor.{0}) i a c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) i (twoFibreProductComm c c) ≪≫
        (associator (B := SchPseudofunctor.{0}) i b c).symm
    cell ≪≫ zb = za →
    IsDmKernelEdge c hP hZ M e D hD (i.vcomp a) y za r va →
    IsDmKernelEdge c hP hZ M e D hD (i.vcomp b) y zb r vb →
    va = vb ≫ dmKernelPath c hP hZ M e D hD i := by
  intro R hR a b L U e he D hD i y za zb N r va vb ci hcell ha hb
  exact kernelTriangleOverMaps
    (P := P.toSchPseudofunctor) (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor) (S := SchPseudofunctor.{0}) (D := D.toSchPseudofunctor)
    (E := DifferentialStackModules D) c a b (twoFibreProductComm c c)
    (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M)
    (dmKernelPath c hP hZ M e D hD) (he D hD)
    i y za zb r va vb hcell ha hb

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module_span
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Bicategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- It suffices to verify the equation with the three paths written as
conjugated pullbacks of the inverse of an arbitrary module isomorphism. -/
theorem dmModuleKernelCocycle_of_paths {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (M : DifferentialStackModules P)
    (e : (dmModulePullback (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hP
        (dmStackFibreProduct_isDeligneMumford c c hP hZ hP)).obj M ≅
      (dmModulePullback (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hP
        (dmStackFibreProduct_isDeligneMumford c c hP hZ hP)).obj M)
    (law : ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
      (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
      (h₀ : i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) =
        k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
      (h₁ : i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) =
        j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c))
      (h₂ : j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) =
        k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)),
      let cell (l : StackInGroupoids.Hom D (twoFibreProductStack c c)) :=
        (associator (B := SchPseudofunctor.{0}) l (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) l (twoFibreProductComm c c) ≪≫
        (associator (B := SchPseudofunctor.{0}) l (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) c).symm
      cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₁) c ≪≫ cell j ≪≫
          whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₂) c =
        whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₀) c ≪≫ cell k →
      ((dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app M ≫
          (dmModulePullback j (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map e.inv ≫
          (dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₁.symm) ≫
      ((dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app M ≫
          (dmModulePullback i (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map e.inv ≫
          (dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₀) =
      eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₂) ≫
      ((dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app M ≫
          (dmModulePullback k (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map e.inv ≫
          (dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD
            (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app M)) :
    dmModuleKernelCocycle c hP hZ M e := by
  refine dmModuleKernelCocycle_of_span c hP hZ M e ?_
  intro D hD
  refine moduleSpanTransport_intro (P := P) (Z := Z) (R := twoFibreProductStack c c) (D := D)
    c (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)
    (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) (twoFibreProductComm c c)
    hP (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD M e
    (dmKernelPath c hP hZ M e D hD) ?_ ?_
  · with_reducible exact dmKernelPath_apply c hP hZ M e D hD
  · with_reducible exact law D hD
end HodgeAtoms

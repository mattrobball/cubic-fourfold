module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple_elim
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cocycle_aux
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cocycle_vertex

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory

/-- The inverse edge paths compose at each test triple satisfying the cell identity. -/
theorem dmModuleTransition_onTriple
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple c p act O)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M) :
    ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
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
      ((dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback j (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp j (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫ (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₁.symm)) ≫ ((dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback i (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp i (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) ≫ (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₀)) = (eqToHom (congrArg (fun g : StackInGroupoids.Hom D P => (dmModulePullback g hP hD).obj ((dmModulePullback p hX hP).obj M)) h₂)) ≫ ((dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app ((dmModulePullback p hX hP).obj M) ≫ (dmModulePullback k (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X) act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) O.before O.afterAction hX hP hGX (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫ (dmModulePullbackComp k (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app ((dmModulePullback p hX hP).obj M)) := by
  intro D hD i j k h₀ h₁ h₂ cell hc
  refine dmTorsorActionTriple_elim c p act O hO D hD i j k h₀ h₁ h₂ hc ?_
  intro τ ei ej ek h1 h2 h3
  exact dmModuleTransition_cocycle_aux c p act O hX hP hZ hGX M l hD i j k h₀ h₁ h₂ τ ei ej ek
    (dmModuleTransition_vertex1 (ht := ht) c p act O hX hP hZ hGX M hD i j k h₀ τ ei ek h1)
    (dmModuleTransition_vertex2 (ht := ht) c p act O hX hP hZ hGX M hD i j k h₁ τ ei ej h2)
    (dmModuleTransition_vertex3 (ht := ht) c p act O hX hP hZ hGX M hD i j k h₂ τ ej ek h3)
end HodgeAtoms

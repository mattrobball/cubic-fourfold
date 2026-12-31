module

public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.StackMorphismHasTransportNaturality
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory






/-- Composition preserves naturality induced by object equalities. -/
theorem StackMorphismHasTransportNaturality.comp {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {K L N : StackInGroupoidsOn.{u, v, w, z} J}
    {α : K ⟶ L} {β : L ⟶ N}
    (hα : StackMorphismHasTransportNaturality α) (hβ : StackMorphismHasTransportNaturality β) :
    StackMorphismHasTransportNaturality (α ≫ β) := by
  intro V W v x
  obtain ⟨e, he⟩ := hα v x
  obtain ⟨d, hd⟩ := hβ v ((α.hom.app V).toFunctor.obj x)
  refine ⟨(congrArg (β.hom.app W).toFunctor.obj e).trans d, ?_⟩
  have hcomp : ((Pseudofunctor.StrongTrans.vcomp α.hom β.hom).naturality v).hom.toNatTrans.app x =
      (β.hom.app W).toFunctor.map ((α.hom.naturality v).hom.toNatTrans.app x) ≫
        (β.hom.naturality v).hom.toNatTrans.app ((α.hom.app V).toFunctor.obj x) := by
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl]
    change 𝟙 _ ≫ (β.hom.app W).toFunctor.map ((α.hom.naturality v).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (β.hom.naturality v).hom.toNatTrans.app ((α.hom.app V).toFunctor.obj x) ≫ 𝟙 _ = _
    simp
  change ((Pseudofunctor.StrongTrans.vcomp α.hom β.hom).naturality v).hom.toNatTrans.app x = _
  rw [hcomp, he, hd, eqToHom_map, eqToHom_trans]
  rfl



end HodgeAtoms

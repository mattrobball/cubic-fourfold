module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api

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
/-- Pulling a square along a test and composing with the counit gives the two evaluated faces. -/
theorem dmModuleFaceAtTest
    {P Z R W D : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (a b : StackInGroupoids.Hom R P) (u : StackInGroupoids.Hom W Z)
    (i : StackInGroupoids.Hom D R) (q : StackInGroupoids.Hom D W)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (i.vcomp (a.vcomp c)) (q.vcomp u))
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (hR : IsDeligneMumford R)
    (w : IsDeligneMumford W) (hD : IsDeligneMumford D)
    (X : DifferentialStackModules Z) (M : DifferentialStackModules P)
    (ε : (dmModulePullback c hZ hP).obj X ⟶ M) :
    let za := (associator (B := SchPseudofunctor.{0}) i a c) ≪≫ cell
    let zb := (associator (B := SchPseudofunctor.{0}) i b c) ≪≫
      (whiskerLeftIso (B := SchPseudofunctor.{0}) i χ).symm ≪≫ cell
    let I := dmModulePullback i hR hD
    let σ := dmModuleSquareOfCell (a.vcomp c) i u q cell hZ hR w hD
    let θ := dmModuleSquareOfCell c a c b χ hZ hP hP hR
    let α := (dmModulePullbackComp a c hR hP hZ).symm
    ((dmModuleSquareOfCell c (i.vcomp a) u q za hZ hP w hD).inv.app X ≫
      (dmModulePullback (i.vcomp a) hP hD).map ε ≫ (dmModulePullbackComp i a hD hR hP).inv.app M =
      σ.inv.app X ≫ I.map (α.hom.app X) ≫ I.map ((dmModulePullback a hP hR).map ε)) ∧
    ((dmModuleSquareOfCell c (i.vcomp b) u q zb hZ hP w hD).inv.app X ≫
      (dmModulePullback (i.vcomp b) hP hD).map ε ≫ (dmModulePullbackComp i b hD hR hP).inv.app M =
      σ.inv.app X ≫ I.map (α.hom.app X) ≫ I.map (θ.hom.app X) ≫
        I.map ((dmModulePullback b hP hR).map ε)) := by
  intro za zb I σ θ α
  constructor
  · have hnat := (dmModulePullbackComp i a hD hR hP).inv.naturality ε
    simp only [Functor.comp_map] at hnat
    have hassoc := dmModulePullbackComp_inv_associator hZ hP hR hD c a i X
    have hassoc_eq : (associator (B := SchPseudofunctor.{0}) i a c) =
        Pseudofunctor.StrongTrans.associator i a c := rfl
    have hza_inv : (etalePullbackTwoIso hZ hD
        ((Pseudofunctor.StrongTrans.associator i a c) ≪≫ cell)).inv.app X =
        (etalePullbackTwoIso hZ hD cell).inv.app X ≫
          (etalePullbackTwoIso hZ hD (Pseudofunctor.StrongTrans.associator i a c)).inv.app X := by
      rw [etalePullbackTwoIso_trans]
      simp only [Iso.trans_inv, NatTrans.comp_app]
    dsimp only [za, σ, I, α]
    rw [hassoc_eq, dmModuleSquareOfCell_inv_app, dmModuleSquareOfCell_inv_app]
    simp only [Iso.symm_hom, Category.assoc]
    rw [hnat, reassoc_of% hassoc, hza_inv]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  · have hnat := (dmModulePullbackComp i b hD hR hP).inv.naturality ε
    simp only [Functor.comp_map] at hnat
    have hassoc := dmModulePullbackComp_inv_associator hZ hP hR hD c b i X
    have hw := dmModulePullbackComp_inv_whiskerLeft hZ hR hD χ i X
    have hassoc_eq : (associator (B := SchPseudofunctor.{0}) i b c) =
        Pseudofunctor.StrongTrans.associator i b c := rfl
    have hzb_inv : (etalePullbackTwoIso hZ hD
        ((Pseudofunctor.StrongTrans.associator i b c) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i χ).symm ≪≫ cell)).inv.app X =
        (etalePullbackTwoIso hZ hD cell).inv.app X ≫
          (etalePullbackTwoIso hZ hD
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i χ).symm).inv.app X ≫
          (etalePullbackTwoIso hZ hD (Pseudofunctor.StrongTrans.associator i b c)).inv.app X := by
      rw [etalePullbackTwoIso_trans, etalePullbackTwoIso_trans]
      simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc]
    have hWsymm := dmModuleFaceEtaleTwoIsoSymmInvApp hZ hD
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i χ) X
    dsimp only [zb, σ, θ, I, α]
    rw [hassoc_eq, dmModuleSquareOfCell_inv_app, dmModuleSquareOfCell_inv_app,
      dmModuleSquareOfCell_hom_app]
    simp only [Iso.symm_hom, Category.assoc, Functor.map_comp]
    rw [hnat, reassoc_of% hassoc, hzb_inv]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [hWsymm, reassoc_of% hw]
    have hcancel : (dmModulePullback i hR hD).map
        ((dmModulePullbackComp a c hR hP hZ).inv.app X) ≫
        (dmModulePullback i hR hD).map
          ((dmModulePullbackComp a c hR hP hZ).hom.app X) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hcancel]

end HodgeAtoms

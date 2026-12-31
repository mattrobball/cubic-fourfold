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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces

/-- The pasted cell of the kernel-pair square and the chart square is the
congruence cell of the first projection followed by the fibre-product
commutation cell over the chart. -/
theorem dmLiftEdgeCompatible_pasteCell
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let D := twoFibreProductStack c u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
    let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    let edgeCell := (twoFibreProductComm c u) ≪≫ (associator (B := SchPseudofunctor.{0}) q l c).symm
    let i : StackInGroupoids.Hom D R :=
      TauCeti.Stack.twoFiberProduct.lift.{1,0} c c d (q.vcomp l) edgeCell
    let ha : i.vcomp a = d := twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) edgeCell
    let hb : i.vcomp b = q.vcomp l := twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) edgeCell
    pasteSquareCells (twoFibreProductComm c c)
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hb) =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (congrArg (fun k => k.vcomp c) ha) ≪≫ (twoFibreProductComm c u) := by
  intro R hR a b w u D hD d q edgeCell i ha hb
  have hfst : TauCeti.Stack.twoFiberProduct.liftCompFst c c d (q.vcomp l) edgeCell =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ ha := by
    ext X k
    simp [TauCeti.Stack.twoFiberProduct.liftCompFst]
    rfl
  have hsnd : TauCeti.Stack.twoFiberProduct.liftCompSnd c c d (q.vcomp l) edgeCell =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hb := by
    ext X k
    simp [TauCeti.Stack.twoFiberProduct.liftCompSnd]
    rfl
  have hwl := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom c c d (q.vcomp l) edgeCell
  have hwhisk : @Bicategory.whiskerRight SchPseudofunctor.{0} _
        D.toSchPseudofunctor P.toSchPseudofunctor Z.toSchPseudofunctor (i.vcomp a) d
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (i.vcomp a) d ha).hom c =
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory ((i.vcomp a).vcomp c) (d.vcomp c)
        (congrArg (fun x => x.vcomp c) ha)).hom := by
    have h := congrArg Iso.hom (whiskerRightIso_eqToIso ha c)
    simpa only [Bicategory.whiskerRightIso_hom] using h
  have hedge : edgeCell.hom =
      (twoFibreProductComm c u).hom ≫ (associator (B := SchPseudofunctor.{0}) q l c).inv := rfl
  apply Iso.ext
  simp (config := {zeta := false}) only [pasteSquareCells, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    twoFibreProductComm, Category.assoc]
  rw [hwl, hfst, hsnd, hedge, hwhisk]
  have hassocEq : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K),
      Pseudofunctor.StrongTrans.associator f g h = Bicategory.associator f g h :=
    fun f g h => rfl
  simp only [hassocEq]
  dsimp only [i, b]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hmid : @Bicategory.whiskerRight SchPseudofunctor.{0} _
        D.toSchPseudofunctor P.toSchPseudofunctor Z.toSchPseudofunctor (q.vcomp l) (i.vcomp b)
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (i.vcomp b) (q.vcomp l) hb).inv c ≫
      @Bicategory.whiskerRight SchPseudofunctor.{0} _
        D.toSchPseudofunctor P.toSchPseudofunctor Z.toSchPseudofunctor (i.vcomp b) (q.vcomp l)
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (i.vcomp b) (q.vcomp l) hb).hom c =
      𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
  rw [reassoc_of% hmid]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  rfl

end HodgeAtoms

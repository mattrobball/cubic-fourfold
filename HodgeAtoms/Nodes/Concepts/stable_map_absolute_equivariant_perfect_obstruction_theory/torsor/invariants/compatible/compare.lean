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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.congr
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

/-- Pullback of the inverse comparison along a lifted square agrees with
the inverse comparison around the outer rectangle. -/
theorem dmModuleSquarePaste {P Z R W D : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hR : IsDeligneMumford R) (w : IsDeligneMumford W) (hD : IsDeligneMumford D)
    (c : StackInGroupoids.Hom P Z) (a b : StackInGroupoids.Hom R P)
    (l : StackInGroupoids.Hom W P) (i : StackInGroupoids.Hom D R)
    (q : StackInGroupoids.Hom D W) (d : StackInGroupoids.Hom D P)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (δ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp (l.vcomp c)))
    (ha : i.vcomp a = d) (hb : i.vcomp b = q.vcomp l)
    (hp : pasteSquareCells α (eqToIso hb) =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (congrArg (fun k => k.vcomp c) ha) ≪≫ δ)
    (N : SheafOfModules (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))) :
    let M := (dmModulePullback c hZ hP).obj N
    (dmModulePullbackComp q l hD w hP).hom.app M ≫
      (dmModulePullbackCongr hP hD hb.symm).hom.app M ≫
      (dmModulePullbackComp i b hD hR hP).inv.app M ≫
      (dmModulePullback i hR hD).map ((dmModuleSquareOfCell c a c b α hZ hP hP hR).inv.app N) ≫
      (dmModulePullbackComp i a hD hR hP).hom.app M ≫
      (dmModulePullbackCongr hP hD ha).hom.app M =
    (dmModulePullback q w hD).map ((dmModulePullbackComp l c w hP hZ).hom.app N) ≫
      (dmModuleSquareOfCell c d (l.vcomp c) q δ hZ hP w hD).inv.app N := by
  subst d
  rw [eqToIso_refl, Iso.refl_trans] at hp
  subst δ
  intro M
  have h := squarePullbackMap_paste hP hZ hR hP hD w c c a b l i q α (eqToIso hb)
    (𝟙 ((dmModulePullback c hZ hP).obj N)) (𝟙 ((dmModulePullback l hP w).obj M))
  rw [squarePullbackMap_def, squarePullbackMap_def, squarePullbackMap_def] at h
  rw [(dmModulePullback b hP hR).map_id, (dmModulePullback q w hD).map_id,
    (dmModulePullback l hP w).map_id, Category.comp_id] at h
  erw [Category.comp_id ((dmModulePullbackComp b c hR hP hZ).inv.app N),
    Category.comp_id ((dmModulePullbackComp q l hD w hP).inv.app M),
    Category.comp_id ((dmModulePullbackComp l c w hP hZ).inv.app N)] at h
  erw [← dmModuleSquareOfCell_hom_app c a c b α hZ hP hP hR N,
    ← reassoc_of% (dmModuleSquareOfCell_hom_app c (i.vcomp a) (l.vcomp c) q
      (pasteSquareCells α (eqToIso hb)) hZ hP w hD N)] at h

  erw [dmModulePullbackCongr_def hP hD (rfl : i.vcomp a = i.vcomp a), eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, dmModulePullbackCongr_eq_etaleIso hP hD (eqToIso hb) hb.symm rfl, Iso.symm_hom]
  let A := (dmModulePullbackComp i a hD hR hP).app M
  let B := (dmModulePullback i hR hD).mapIso ((dmModuleSquareOfCell c a c b α hZ hP hP hR).app N)
  let C := (dmModulePullbackComp i b hD hR hP).app M
  let E := (etalePullbackTwoIso hP hD (eqToIso hb)).app M
  let F := (dmModulePullbackComp q l hD w hP).app M
  let G := (dmModuleSquareOfCell c (i.vcomp a) (l.vcomp c) q
    (pasteSquareCells α (eqToIso hb)) hZ hP w hD).app N
  let H := (dmModulePullback q w hD).mapIso ((dmModulePullbackComp l c w hP hZ).app N)
  have he : A.symm ≪≫ B ≪≫ C ≪≫ E ≪≫ F.symm = G ≪≫ H.symm := Iso.ext h
  have hi := congrArg Iso.inv he
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc] at hi
  exact hi

end HodgeAtoms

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
/-- Transport from the lift of the chart to the other point of the fibre
product, by the inverse kernel-pair isomorphism. -/
def dmModuleLiftEdge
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
    ∀ _e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let D := twoFibreProductStack c u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
    let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    (dmModulePullback q w hD).obj ((dmModulePullback l hP w).obj M) ≅
      (dmModulePullback d hP hD).obj M := by
  intro R hR a b L U e w u D hD d q
  let edgeCell := (twoFibreProductComm c u) ≪≫ (associator (B := SchPseudofunctor.{0}) q l c).symm
  let i : StackInGroupoids.Hom D R :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} c c d (q.vcomp l) edgeCell
  have ha : i.vcomp a = d := twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) edgeCell
  have hb : i.vcomp b = q.vcomp l := twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) edgeCell
  exact (dmModulePullbackComp q l hD w hP).app M ≪≫
    (dmModulePullbackCongr hP hD hb.symm).app M ≪≫
    ((dmModulePullbackComp i b hD hR hP).app M).symm ≪≫
    (dmModulePullback i hR hD).mapIso e.symm ≪≫
    (dmModulePullbackComp i a hD hR hP).app M ≪≫
    (dmModulePullbackCongr hP hD ha).app M

/-- Pullback along a morphism admitting a strict section is faithful. -/
theorem dmModulePullback_faithful_of_section {P W : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom P W) (hW : IsDeligneMumford W) (hP : IsDeligneMumford P)
    (s : StackInGroupoids.Hom W P) (hs : s.vcomp q = Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) :
    (dmModulePullback q hW hP).Faithful := by
  let i := dmModulePullbackComp s q hW hP hW ≪≫ dmModulePullbackCongr hW hW hs ≪≫ dmModulePullbackId hW
  constructor
  intro X Y f g h
  have hf := i.hom.naturality f
  have hg := i.hom.naturality g
  dsimp only [Functor.comp_map, Functor.id_map] at hf hg
  rw [h] at hf
  exact (cancel_epi (i.hom.app X)).mp (hf.symm.trans hg)

end HodgeAtoms

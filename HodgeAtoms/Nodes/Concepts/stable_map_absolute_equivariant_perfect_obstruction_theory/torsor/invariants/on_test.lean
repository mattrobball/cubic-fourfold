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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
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
/-- On every test over the chart, the local extension evaluates to the edge from the test point to the lifted point. -/
theorem dmLiftEdgeOnTest
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let _F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    ∀ t : S.obj M ⟶ V.obj (G.obj M), DmIsLiftEdgeExtension c hP hZ l M e t →
    ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
      (d : StackInGroupoids.Hom D P) (q : StackInGroupoids.Hom D (schemeStack W))
      (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
        (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp u)),
    let Q := dmModulePullback q w hD
    let δ := dmModuleSquareOfCell c d u q z hZ hP w hD
    let ε := (dmModulePullbackAdj c hZ hP).counit.app M
    IsDmKernelEdge c hP hZ M e D hD d (q.vcomp l)
      (z ≪≫ (associator (B := SchPseudofunctor.{0}) q l c).symm)
      ((dmModulePullbackComp q l hD w hP).hom.app M)
      (Q.map t ≫ δ.inv.app (G.obj M) ≫ (dmModulePullback d hP hD).map ε) := by
  intro R hR a b F L U θ e w u G S V t ht D hD d q z
  let T := twoFibreProductStack c u
  let d₀ : StackInGroupoids.Hom T P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
  let q₀ : StackInGroupoids.Hom T (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
  obtain ⟨g,hd,hq,hz⟩ : ∃ (g : StackInGroupoids.Hom D T) (hd : d = g.vcomp d₀) (hq : q = g.vcomp q₀),
      whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hd) c ≪≫
        (associator (B := SchPseudofunctor.{0}) g d₀ c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) g (twoFibreProductComm c u) ≪≫
        (associator (B := SchPseudofunctor.{0}) g q₀ u).symm =
        z ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hq) u :=
    ⟨TauCeti.Stack.twoFiberProduct.lift.{1,0} c u d q z,
      (twoFiberProduct_lift_comp_fst_eq d q z).symm,
      (twoFiberProduct_lift_comp_snd_eq d q z).symm,
      twoFiberProduct_lift_cell c u d q z⟩
  subst d q
  rw [whiskerRightIso_eqToIso, whiskerRightIso_eqToIso, eqToIso_refl, eqToIso_refl, Iso.refl_trans] at hz
  replace hz := hz.trans (Iso.trans_refl z)
  subst z
  exact dmLiftEdgeOnComposite c hP hZ l M e t ht D hD g

end HodgeAtoms

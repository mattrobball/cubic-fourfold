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
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.reindex
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.coord.api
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
/-- On a composite through the chart fibre product, the local extension evaluates to the edge from the test point to the lifted point. -/
theorem dmLiftEdgeOnComposite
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
    ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D),
    let T := twoFibreProductStack c u
    let d : StackInGroupoids.Hom T P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom T (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    ∀ g : StackInGroupoids.Hom D T,
    let z' := (associator (B := SchPseudofunctor.{0}) g d c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g (twoFibreProductComm c u) ≪≫
      (associator (B := SchPseudofunctor.{0}) g q u).symm
    let Q := dmModulePullback (g.vcomp q) w hD
    let δ := dmModuleSquareOfCell c (g.vcomp d) u (g.vcomp q) z' hZ hP w hD
    let ε := (dmModulePullbackAdj c hZ hP).counit.app M
    IsDmKernelEdge c hP hZ M e D hD (g.vcomp d) ((g.vcomp q).vcomp l)
      (z' ≪≫ (associator (B := SchPseudofunctor.{0}) (g.vcomp q) l c).symm)
      ((dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M)
      (Q.map t ≫ δ.inv.app (G.obj M) ≫ (dmModulePullback (g.vcomp d) hP hD).map ε) := by
  intro R hR a b F L U θ e w u G S V t ht D hD T d q g z' Q δ ε
  let hT := dmStackFibreProduct_isDeligneMumford c u hP hZ w
  let z := twoFibreProductComm c u
  let edge := z ≪≫ (associator (B := SchPseudofunctor.{0}) q l c).symm
  let i : StackInGroupoids.Hom T R := TauCeti.Stack.twoFiberProduct.lift.{1,0} c c d (q.vcomp l) edge
  have ha : d = i.vcomp a := (twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) edge).symm
  have hb : q.vcomp l = i.vcomp b := (twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) edge).symm
  have pa : g.vcomp d = (g.vcomp i).vcomp a :=
    (congrArg (fun x => g.vcomp x) ha).trans (strongTrans_vcomp_assoc g i a).symm
  have pb : (g.vcomp q).vcomp l = (g.vcomp i).vcomp b :=
    (strongTrans_vcomp_assoc g q l).trans
      ((congrArg (fun x => g.vcomp x) hb).trans (strongTrans_vcomp_assoc g i b).symm)
  refine isDmKernelEdge_of_coordinates c hP hZ M e D hD (g.vcomp d) ((g.vcomp q).vcomp l)
    (z' ≪≫ (associator (B := SchPseudofunctor.{0}) (g.vcomp q) l c).symm)
    ((dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M)
    (Q.map t ≫ δ.inv.app (G.obj M) ≫ (dmModulePullback (g.vcomp d) hP hD).map ε)
    (g.vcomp i) pa pb ?_ ?_
  · exact dmLiftEdge_paste c a b l d q i g ha hb pa pb (twoFibreProductComm c c) z
      (twoFiberProduct_lift_cell c c d (q.vcomp l) edge)
  · have hn := dmLiftEvaluation_precomp hP w hZ hT hD c u d q g z (G.obj M) M (S.obj M) t ε
    unfold DmIsLiftEdgeExtension at ht
    dsimp only at ht hn
    rw [ht] at hn
    refine dmLiftEdge_reindex hP w hR hT hD a b l d q i g ha hb pa pb M e.inv
      (Q.map t ≫ δ.inv.app (G.obj M) ≫ (dmModulePullback (g.vcomp d) hP hD).map ε)
      ?_
    simp only [Category.assoc]
    exact hn

end HodgeAtoms

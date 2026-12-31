module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two points of stacks with the same image in a common target are the two projections
of a point of the 2-fibre product: representatives agree over a common field. -/
@[blueprint "stack_points_two_fibre_product_lift"]
theorem exists_twoFiberProduct_point {Y Z W : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y W) (f : StackInGroupoids.Hom Z W)
    (p : StackPoints Y) (q : StackPoints Z)
    (h : stackPointsMap g p = stackPointsMap f q) :
    ∃ r : StackPoints (twoFibreProductStack g f),
      stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) r = p ∧
      stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g f) r = q := by
  obtain ⟨a, ha⟩ := StackPoints.exists_rep p
  obtain ⟨S, hS, x⟩ := a
  obtain ⟨b, hb⟩ := StackPoints.exists_rep q
  obtain ⟨T, hT, z⟩ := b
  have hp : p = StackPoints.mk ⟨S, hS, x⟩ := ha.symm
  have hq : q = StackPoints.mk ⟨T, hT, z⟩ := hb.symm
  have hfg : stackPointsMap f (StackPoints.mk ⟨T, hT, z⟩) =
      stackPointsMap g (StackPoints.mk ⟨S, hS, x⟩) := by
    rw [← hq, ← hp]; exact h.symm
  rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hfg
  rw [stackPointsMap_mk, stackPointsMap_mk] at hfg
  have heqv : Relation.EqvGen StackPoints.Rel
      (⟨T, hT, (f.app (.mk (op T))).toFunctor.obj z⟩ :
        StackFieldPoint W.toSchPseudofunctor)
      (⟨S, hS, (g.app (.mk (op S))).toFunctor.obj x⟩ :
        StackFieldPoint W.toSchPseudofunctor) := by
    have hmk : StackPoints.mk (⟨T, hT, (f.app (.mk (op T))).toFunctor.obj z⟩ :
          StackFieldPoint W.toSchPseudofunctor) =
        StackPoints.mk (⟨S, hS, (g.app (.mk (op S))).toFunctor.obj x⟩ :
          StackFieldPoint W.toSchPseudofunctor) := by
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact hfg
    exact StackPoints.mk_eq_mk.mp hmk
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := (stackPoints_exact (A := W)
    (a := ⟨T, hT, (f.app (.mk (op T))).toFunctor.obj z⟩)
    (b := ⟨S, hS, (g.app (.mk (op S))).toFunctor.obj x⟩)).mp hfg
  let xL := (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x
  let zL := (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z
  have eW : (f.app (.mk (op L))).toFunctor.obj zL ≅
      (g.app (.mk (op L))).toFunctor.obj xL :=
    (Cat.Hom.toNatIso (f.naturality i.op.toLoc)).app z ≪≫ e ≪≫
      (Cat.Hom.toNatIso (g.naturality j.op.toLoc)).symm.app x
  let yL : (twoFibreProductStack g f).toSchPseudofunctor.obj (.mk (op L)) :=
    Limits.CategoricalPullback.mk xL zL eW.symm
  refine ⟨StackPoints.mk ⟨L, hL, yL⟩, ?_, ?_⟩
  · have hfst : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f)
        (StackPoints.mk ⟨L, hL, yL⟩) =
      StackPoints.mk ⟨L, hL, xL⟩ := by
      have h1 := stackPointsMap_mk (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) L hL yL
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact h1
    rw [hfst, hp]
    exact StackPoints.mk_eq_of_pullback_iso hL hS hL (𝟙 L) j
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op L)))).app xL)
  · have hsnd : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g f)
        (StackPoints.mk ⟨L, hL, yL⟩) =
      StackPoints.mk ⟨L, hL, zL⟩ := by
      have h1 := stackPointsMap_mk (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g f) L hL yL
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact h1
    rw [hsnd, hq]
    exact StackPoints.mk_eq_of_pullback_iso hL hT hL (𝟙 L) i
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app zL)

end HodgeAtoms.Stack

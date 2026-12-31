module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The first projection of a 2-fibre product of stacks is surjective on stack points as soon
as every stack point of the common target hit by the first leg is hit by the second leg:
representatives of the two sides agree over a common field, where they form an object of the
fibre product. -/
@[blueprint "stack_points_fst_surjective_of_range"]
theorem stackPointsMap_twoFiberProduct_fst_surjective_of_range_subset
    {Y Z W : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y W)
    (f : StackInGroupoids.Hom Z W)
    (h : Set.range (stackPointsMap g) ⊆ Set.range (stackPointsMap f)) :
    Function.Surjective
      (stackPointsMap (X := twoFibreProductStack g f)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f)) := by
  -- Agreement over a common field, extracted from equality of stack points: induct on the
  -- generating equivalence relation, composing agreements by
  -- `StackPoints.rel_trans` (this is the direction of `stackPoints_exact` used here).
  have hexact : ∀ {A : StackInGroupoids.{u}}
      {a b : StackFieldPoint A.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((A.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (A.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro A a b hab
    induction hab with
    | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
    | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
  intro p
  obtain ⟨a, ha⟩ := StackPoints.exists_rep (show StackPoints Y from p)
  obtain ⟨S, hS, x⟩ := a
  have hp : p = StackPoints.mk ⟨S, hS, x⟩ := ha.symm
  have hmem : stackPointsMap g p ∈ Set.range (stackPointsMap f) := h ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hmem
  obtain ⟨b, hb⟩ := StackPoints.exists_rep (show StackPoints Z from q)
  obtain ⟨T, hT, z⟩ := b
  have hq' : q = StackPoints.mk ⟨T, hT, z⟩ := hb.symm
  -- The two images in W are the same stack point.
  have hfg : stackPointsMap f (StackPoints.mk ⟨T, hT, z⟩) =
      stackPointsMap g (StackPoints.mk ⟨S, hS, x⟩) := by
    rw [← hq', ← hp]; exact hq
  rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hfg
  rw [stackPointsMap_mk, stackPointsMap_mk] at hfg
  -- Pass to a common field over which the two W-objects are isomorphic.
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
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hexact heqv
  -- The objects over the common field, and the identification of their images in W.
  let xL := (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x
  let zL := (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z
  have eW : (f.app (.mk (op L))).toFunctor.obj zL ≅
      (g.app (.mk (op L))).toFunctor.obj xL :=
    (Cat.Hom.toNatIso (f.naturality i.op.toLoc)).app z ≪≫ e ≪≫
      (Cat.Hom.toNatIso (g.naturality j.op.toLoc)).symm.app x
  let yL : (twoFibreProductStack g f).toSchPseudofunctor.obj (.mk (op L)) :=
    Limits.CategoricalPullback.mk xL zL eW.symm
  refine ⟨StackPoints.mk ⟨L, hL, yL⟩, ?_⟩
  have hfst : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f)
        (StackPoints.mk ⟨L, hL, yL⟩) =
      StackPoints.mk ⟨L, hL, xL⟩ := by
    have h1 := stackPointsMap_mk (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) L hL yL
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact h1
  rw [hfst, hp]
  exact StackPoints.mk_eq_of_pullback_iso hL hS hL (𝟙 L) j
    ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op L)))).app xL)

end HodgeAtoms.Stack

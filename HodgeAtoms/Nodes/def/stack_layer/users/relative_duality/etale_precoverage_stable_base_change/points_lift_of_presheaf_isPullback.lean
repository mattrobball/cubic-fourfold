module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Through a pullback square of presheaves of sets on schemes, points of the two sources with
equal image in the target lift to a point of the pullback. -/
@[blueprint "points_lift_of_presheaf_isPullback"]
theorem points_lift_of_presheaf_isPullback {P A B C : SchemePresheaf.{u}}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {a : A ⟶ C} {b : B ⟶ C}
    (h : IsPullback p₁ p₂ a b) (x : Points A) (y : Points B)
    (hxy : Points.map a x = Points.map b y) :
    ∃ z : Points P, Points.map p₁ z = x := by
  induction x using Points.ind with
  | mk s =>
  induction y using Points.ind with
  | mk t =>
  have hmk : Points.mk ⟨s.S, s.isSpecOfField, a.app (op s.S) s.x⟩ =
      Points.mk ⟨t.S, t.isSpecOfField, b.app (op t.S) t.x⟩ := by
    simpa only [Points.map_mk] using hxy
  obtain ⟨L, hL, i, j, hij⟩ := (points_mk_eq_iff (X := C)).1 hmk
  have heq : a.app (op L) (A.map i.op s.x) = b.app (op L) (B.map j.op t.x) := by
    have ha : a.app (op L) (A.map i.op s.x) =
        C.map i.op (a.app (op s.S) s.x) := by
      simp [NatTrans.naturality_apply]
    have hb : b.app (op L) (B.map j.op t.x) =
        C.map j.op (b.app (op t.S) t.x) := by
      simp [NatTrans.naturality_apply]
    rw [ha, hb]
    exact hij
  obtain ⟨z, hz₁, -⟩ :=
    ((CategoryTheory.Limits.Types.isPullback_iff _ _ _ _).1 (h.app (op L))).2.2 _ _ heq
  refine ⟨Points.mk ⟨L, hL, z⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨L, hL, 𝟙 L, i, ?_⟩
  simpa using hz₁

end HodgeAtoms.Stack

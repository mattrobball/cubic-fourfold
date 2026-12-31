module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Pulling back a closed piece preserves its image by inverse image
and identifies each of its marked sections with the original section
after projection. -/
theorem bigJFixed_piece_pull {U V : Scheme.{0}} {m n : ℕ}
    (P : PointedPrestableFamily U m) (G : PointedPrestableFamily U n)
    (i : P.total ⟶ G.total) [IsClosedImmersion i] (hi : i ≫ G.toBase = P.toBase)
    (v : V ⟶ U) :
    let X := P.pullback v
    let Y := G.pullback v
    let p := pullback.fst P.toBase v
    let q := pullback.fst G.toBase v
    ∃ j : X.total ⟶ Y.total, IsClosedImmersion j ∧ IsPullback j p q i ∧
      Set.range j = q ⁻¹' Set.range i ∧ j ≫ Y.toBase = X.toBase ∧
      ∀ a, X.marking a ≫ j ≫ q = v ≫ P.marking a ≫ i := by
  intro X Y p q
  have h : IsPullback q Y.toBase G.toBase v := IsPullback.of_hasPullback _ _
  have w : (p ≫ i) ≫ G.toBase = X.toBase ≫ v := by
    rw [Category.assoc,hi]
    exact pullback.condition
  let j := h.lift _ _ w
  have hj : j ≫ q = p ≫ i := h.lift_fst _ _ _
  have hb : j ≫ Y.toBase = X.toBase := h.lift_snd _ _ _
  have sq : IsPullback j p q i := by
    refine IsPullback.of_right ?_ hj h.flip
    rw [hb,hi]
    exact (IsPullback.of_hasPullback _ _).flip
  have closed : IsClosedImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) sq.flip
      inferInstance
  refine ⟨j,closed,sq,Stacks.Chow.range_eq_preimage_range_of_isPullback sq,hb,?_⟩
  intro a
  rw [hj,← Category.assoc,show X.marking a ≫ p = v ≫ P.marking a from
    P.pullback_marking_fst _ _,Category.assoc]
end HodgeAtoms

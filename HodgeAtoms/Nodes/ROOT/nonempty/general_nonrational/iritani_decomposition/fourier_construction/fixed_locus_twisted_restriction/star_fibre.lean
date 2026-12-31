module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.core_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On a closed geometric fibre of a star the centre is exactly the
output component over the given subset, provided the component on
each branch through its attaching point is a singleton. -/
theorem bigJFixed_star_fibre {S Y : Scheme.{0}} {f : Y ⟶ S}
    {U V : Over S} [Subsingleton V.left] (v : V ⟶ U) [IsClosedImmersion v.left]
    (y : V.left) (Z : Set Y) {m l : ℕ} (G : MarkedMapObject f U.hom m)
    (P : PointedPrestableFamily U.left l) (a : P.total ⟶ G.of.obj.curve.total)
    [IsClosedImmersion a] (base : a ≫ G.of.obj.curve.toBase = P.toBase)
    (inside : Set.range (a ≫ G.of.obj.map ≫ pullback.fst _ _) ⊆ Z)
    (o : Fin m) (out : Set.range (G.of.obj.curve.marking o) ⊆ Set.range a)
    {I : Type} [Finite I] {n : I → ℕ}
    (Q : ∀ j, MarkedMapObject f U.hom (n j)) (t : ∀ j, Fin (n j))
    (b : ∀ j, (Q j).of.obj.curve.total ⟶ G.of.obj.curve.total)
    [∀ j, IsClosedImmersion (b j)]
    (bb : ∀ j, b j ≫ G.of.obj.curve.toBase = (Q j).of.obj.curve.toBase)
    (bm : ∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ = (Q j).of.obj.map ≫ pullback.fst _ _)
    (cover : ∀ z, z ∈ Set.range a ∨ ∃ j, z ∈ Set.range (b j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (b j)) (Set.range (b k)))
    (meet : ∀ j, Set.range (b j) ∩ Set.range a =
      Set.range ((Q j).of.obj.curve.marking (t j) ≫ b j))
    (thin : ∀ j, let X := (markedMapPull f _ v).obj (Q j)
                 let z := X.of.obj.curve.marking (t j) y
                 connectedComponentIn ((X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z) z = {z}) :
    let M := (markedMapPull f _ v).obj G
    let q := pullback.fst G.of.obj.curve.toBase v.left
    connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z)
      (M.of.obj.curve.marking o y) = q ⁻¹' Set.range a := by
  intro M q
  let D := (M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z
  let A := q ⁻¹' Set.range a
  let B := fun j => q ⁻¹' Set.range (b j)
  obtain ⟨i,ci,_,ran,_,_⟩ := bigJFixed_piece_pull P G.of.obj.curve a base v.left
  have : Nonempty V.left := ⟨y⟩
  have : ConnectedSpace (P.pullback v.left).total :=
    GeometricallyConnected.connectedSpace_of_subsingleton (P.pullback v.left).toBase
  have pc : _root_.IsPreconnected A := by
    rw [show A = Set.range i from ran.symm]
    exact isPreconnected_range i.continuous
  choose p hp single using fun j =>
    bigJFixed_arm_range (Q j) G (b j) (bb j) (bm j) v (t j) y Z (thin j)
  have attach (j) : B j ∩ A = {p j} := by
    change (q ⁻¹' Set.range (b j)) ∩ (q ⁻¹' Set.range a) = _
    rw [← Set.preimage_inter,meet]
    ext z
    constructor
    · rintro ⟨w,hw⟩
      apply q.isClosedEmbedding.injective
      rw [hp,← hw,show w = v.left y from ?_]
      have e := congrArg G.of.obj.curve.toBase hw
      change (((Q j).of.obj.curve.marking (t j) ≫ b j) ≫ G.of.obj.curve.toBase) w = _ at e
      rw [Category.assoc,bb,PointedPrestableFamily.marking_comp_toBase] at e
      exact e.trans (by
        change (q ≫ G.of.obj.curve.toBase) z = v.left y
        rw [pullback.condition]
        exact congrArg v.left (Subsingleton.elim _ _))
    · rintro rfl
      exact ⟨_,(hp j).symm⟩
  refine bigJFixed_core_retract A D B p _ (a.isClosedEmbedding.isClosed_range.preimage q.continuous)
    (fun j => (b j).isClosedEmbedding.isClosed_range.preimage q.continuous) pc ?_ ?_ ?_ ?_ attach ?_
  · change (M.of.obj.curve.marking o ≫ q) y ∈ Set.range a
    rw [show M.of.obj.curve.marking o ≫ q = v.left ≫ G.of.obj.curve.marking o from
      G.of.obj.curve.pullback_marking_fst _ _]
    exact out ⟨_,rfl⟩
  · rintro z ⟨x,hx⟩
    apply inside
    refine ⟨x,?_⟩
    rw [show M.of.obj.map ≫ pullback.fst _ _ = q ≫ G.of.obj.map ≫ pullback.fst _ _ from
      HilbertGraph.markedMapPull_map_fst f _ v G]
    exact congrArg (fun t => (G.of.obj.map ≫ pullback.fst _ _) t) hx
  · exact fun z => cover (q z)
  · exact fun j k h => Set.disjoint_left.mpr fun _ u w => Set.disjoint_left.mp (dis j k h) u w
  · intro j
    rw [show connectedComponentIn (D ∩ B j) (p j) = {p j} from single j,← attach]
    exact Set.inter_subset_right
end HodgeAtoms

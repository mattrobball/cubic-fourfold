module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_fibre_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits
/-- The ambient marking gives a common point in two isomorphic marked fibres. -/
theorem bigJFixed_common_mark {Y U V : Over S} {n : ℕ}
    (G : MarkedMapObject Y.hom U.hom n) (H : MarkedMapObject Y.hom V.hom n)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (p : (markedMapPull Y.hom n v).obj G ⟶ (markedMapPull Y.hom n w).obj H) (j : Fin n) :
    let M := (markedMapPull Y.hom n v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := IsLocalRing.closedPoint ℂ
    ∃ z : M.of.obj.curve.total, q z = G.of.obj.curve.marking j (v.left y) ∧
      (f ≫ r) z = H.of.obj.curve.marking j (w.left y) := by
  intro M f q r y
  let N := (markedMapPull Y.hom n w).obj H
  refine ⟨M.of.obj.curve.marking j y,?_,?_⟩
  · exact congrArg (fun t : S ⟶ G.of.obj.curve.total => t y)
      (G.of.obj.curve.pullback_marking_fst v.left j)
  · have hm : M.of.obj.curve.marking j ≫ f = N.of.obj.curve.marking j :=
      p.iso.hom.hom.curve.marking_comp_hom j
    exact congrArg (fun t : S ⟶ H.of.obj.curve.total => t y)
      ((Category.assoc _ _ r).symm.trans ((congrArg (· ≫ r) hm).trans
        (H.of.obj.curve.pullback_marking_fst w.left j)))

/-- A common central range and matching input and attachment slots identify
the central marked maps on the two complex fibres. -/
theorem bigJFixed_centre_fibre {Y W U V : Over S} (inc : W ⟶ Y) [Mono inc.left]
    {inputs slots : ℕ} (G : MarkedMapObject Y.hom U.hom (inputs+1)) (H : MarkedMapObject Y.hom V.hom (inputs+1))
    (A : MarkedMapObject W.hom U.hom (slots+1)) (B : MarkedMapObject W.hom V.hom (slots+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ H.of.obj.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase)
    (hb : b ≫ H.of.obj.curve.toBase = B.of.obj.curve.toBase)
    (ma : a ≫ G.of.obj.map ≫ pullback.fst _ _ = A.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (mb : b ≫ H.of.obj.map ≫ pullback.fst _ _ = B.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (p : (markedMapPull Y.hom (inputs+1) v).obj G ⟶ (markedMapPull Y.hom (inputs+1) w).obj H) :
    let M := (markedMapPull Y.hom (inputs+1) v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := IsLocalRing.closedPoint ℂ
    q ⁻¹' Set.range a = (f ≫ r) ⁻¹' Set.range b →
    (∀ i : Fin slots, (∃ j : Fin inputs,
      A.of.obj.curve.marking i.castSucc ≫ a = G.of.obj.curve.marking j.castSucc ∧
      B.of.obj.curve.marking i.castSucc ≫ b = H.of.obj.curve.marking j.castSucc) ∨
      ∃ z : M.of.obj.curve.total, q z = (A.of.obj.curve.marking i.castSucc ≫ a) (v.left y) ∧
        (f ≫ r) z = (B.of.obj.curve.marking i.castSucc ≫ b) (w.left y)) →
    A.of.obj.curve.marking (Fin.last slots) ≫ a = G.of.obj.curve.marking (Fin.last inputs) →
    B.of.obj.curve.marking (Fin.last slots) ≫ b = H.of.obj.curve.marking (Fin.last inputs) →
    Nonempty ((markedMapPull W.hom (slots+1) v).obj A ⟶ (markedMapPull W.hom (slots+1) w).obj B) := by
  intro M f q r y hr hm oa ob
  refine bigJFixed_piece_fibre_iso inc G H A B a b ha hb ma mb v w p hr ?_
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [oa,ob]
    exact bigJFixed_common_mark G H v w p (Fin.last inputs)
  · rcases hm k with ⟨j,hj,hj'⟩ | h
    · rw [hj,hj']
      exact bigJFixed_common_mark G H v w p j.castSucc
    · exact h
end HodgeAtoms

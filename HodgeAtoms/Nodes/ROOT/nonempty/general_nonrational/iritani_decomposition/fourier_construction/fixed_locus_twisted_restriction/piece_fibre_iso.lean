module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_iso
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
/-- Recognize the same pointed piece over two complex chart points using
the ambient isomorphism and the images of its marked points. -/
theorem bigJFixed_piece_fibre_iso {Y W U V : Over S} (inc : W ⟶ Y) [Mono inc.left]
    {n m : ℕ} (G : MarkedMapObject Y.hom U.hom n) (H : MarkedMapObject Y.hom V.hom n)
    (A : MarkedMapObject W.hom U.hom m) (B : MarkedMapObject W.hom V.hom m)
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ H.of.obj.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase)
    (hb : b ≫ H.of.obj.curve.toBase = B.of.obj.curve.toBase)
    (ma : a ≫ G.of.obj.map ≫ pullback.fst _ _ = A.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (mb : b ≫ H.of.obj.map ≫ pullback.fst _ _ = B.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (p : (markedMapPull Y.hom n v).obj G ⟶ (markedMapPull Y.hom n w).obj H) :
    let M := (markedMapPull Y.hom n v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := IsLocalRing.closedPoint ℂ
    q ⁻¹' Set.range a = (f ≫ r) ⁻¹' Set.range b →
    (∀ i, ∃ z : M.of.obj.curve.total, q z = (A.of.obj.curve.marking i ≫ a) (v.left y) ∧
      (f ≫ r) z = (B.of.obj.curve.marking i ≫ b) (w.left y)) →
    Nonempty ((markedMapPull W.hom m v).obj A ⟶ (markedMapPull W.hom m w).obj B) := by
  intro M f q r y hr hm
  let N := (markedMapPull Y.hom n w).obj H
  let X := (markedMapPull W.hom m v).obj A
  let Z := (markedMapPull W.hom m w).obj B
  have : IsClosedImmersion v.left := isClosedImmersion_of_comp_eq_id U.hom v.left (Over.w v)
  have : IsClosedImmersion w.left := isClosedImmersion_of_comp_eq_id V.hom w.left (Over.w w)
  have : IsIso f := by
    refine ⟨p.iso.inv.hom.curve.hom,?_,?_⟩
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.hom_inv_id
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.inv_hom_id
  obtain ⟨u,cu,pu,ru,bu,mu⟩ := bigJFixed_piece_pull A.of.obj.curve G.of.obj.curve a ha v.left
  obtain ⟨l,cl,pl,rl,bl,ml⟩ := bigJFixed_piece_pull B.of.obj.curve H.of.obj.curve b hb w.left
  have uf : u ≫ f ≫ N.of.obj.curve.toBase = X.of.obj.curve.toBase := by
    rw [show f ≫ N.of.obj.curve.toBase = M.of.obj.curve.toBase from
      p.iso.hom.hom.curve.hom_comp_toBase]
    exact bu
  have eq : Set.range (u ≫ f) = Set.range l := by
    ext z
    obtain ⟨t,rfl⟩ := f.surjective z
    change f t ∈ Set.range (⇑f ∘ ⇑u) ↔ _
    rw [rl,Set.range_comp,ru,hr]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain rfl := f.isClosedEmbedding.injective he
      exact hx
    · exact fun ht => ⟨t,ht,rfl⟩
  obtain ⟨e,_⟩ := bigJFixed_piece_iso inc.left N.of.obj X.of.obj Z.of.obj (u ≫ f) l
    (by rw [Category.assoc]; exact uf) bl (by
      rw [Category.assoc,← Category.assoc f,show f ≫ N.of.obj.map = M.of.obj.map from
        p.iso.hom.hom.hom_comp_map]
      erw [HilbertGraph.markedMapPull_map_fst Y.hom n v G,← Category.assoc,pu.w,
        Category.assoc,ma,← Category.assoc X.of.obj.map,HilbertGraph.markedMapPull_map_fst W.hom m v A]
      simp only [Category.assoc]) (by
      erw [HilbertGraph.markedMapPull_map_fst Y.hom n w H,← Category.assoc,pl.w,
        Category.assoc,mb,← Category.assoc Z.of.obj.map,HilbertGraph.markedMapPull_map_fst W.hom m w B]
      simp only [Category.assoc]) eq (by
      intro i
      obtain ⟨z,hz,hz'⟩ := hm i
      have h : (X.of.obj.curve.marking i ≫ u) y = z := by
        apply q.isClosedEmbedding.injective
        change ((X.of.obj.curve.marking i ≫ u) ≫ q) y = _
        erw [Category.assoc,mu,hz]
        rfl
      apply r.isClosedEmbedding.injective
      change (f ≫ r) ((X.of.obj.curve.marking i ≫ u) y) = ((Z.of.obj.curve.marking i ≫ l) ≫ r) y
      erw [h,hz',Category.assoc,ml]
      rfl)
  exact ⟨⟨ObjectProperty.isoMk _ e⟩⟩
end HodgeAtoms

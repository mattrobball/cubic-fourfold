module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_pull
import TauCeti.Topology.ConnectedComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The singleton test on a branch fibre gives the same singleton
component inside the corresponding closed subset of the ambient fibre. -/
theorem bigJFixed_arm_range {S Y : Scheme.{0}} {f : Y ⟶ S} {U V : Over S} {m n : ℕ}
    (P : MarkedMapObject f U.hom m) (G : MarkedMapObject f U.hom n)
    (i : P.of.obj.curve.total ⟶ G.of.obj.curve.total) [IsClosedImmersion i]
    (hi : i ≫ G.of.obj.curve.toBase = P.of.obj.curve.toBase)
    (hm : i ≫ G.of.obj.map ≫ pullback.fst _ _ = P.of.obj.map ≫ pullback.fst _ _)
    (v : V ⟶ U) (a : Fin m) (y : V.left) (Z : Set Y) :
    let X := (markedMapPull f _ v).obj P
    let M := (markedMapPull f _ v).obj G
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let D := (M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z
    let x := X.of.obj.curve.marking a y
    connectedComponentIn ((X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z) x = {x} →
    ∃ z : M.of.obj.curve.total, q z = (P.of.obj.curve.marking a ≫ i) (v.left y) ∧
      connectedComponentIn (D ∩ q ⁻¹' Set.range i) z = {z} := by
  intro X M q D x single
  obtain ⟨j,cj,sq,ran,_,mark⟩ := bigJFixed_piece_pull P.of.obj.curve G.of.obj.curve i hi v.left
  let p := pullback.fst P.of.obj.curve.toBase v.left
  have map : j ≫ M.of.obj.map ≫ pullback.fst _ _ = X.of.obj.map ≫ pullback.fst _ _ := by
    have h : M.of.obj.map ≫ pullback.fst _ _ = q ≫ G.of.obj.map ≫ pullback.fst _ _ :=
      HilbertGraph.markedMapPull_map_fst f _ v G
    have h' : X.of.obj.map ≫ pullback.fst _ _ = p ≫ P.of.obj.map ≫ pullback.fst _ _ :=
      HilbertGraph.markedMapPull_map_fst f _ v P
    rw [h,h',← Category.assoc,show j ≫ q = p ≫ i from sq.w,Category.assoc,hm]
  refine ⟨j x,congrArg (fun t : V.left ⟶ G.of.obj.curve.total => t y) (mark a),?_⟩
  have eq : j ⁻¹' (D ∩ Set.range j) = (X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z := by
    rw [Set.preimage_inter,show j ⁻¹' Set.range j = Set.univ from
      Set.eq_univ_of_forall (fun z => Set.mem_range_self z),Set.inter_univ,← map]
    rfl
  rw [show q ⁻¹' Set.range i = Set.range j from ran.symm]
  rw [← j.isClosedEmbedding.isInducing.image_connectedComponentIn_preimage
    (show connectedComponentIn (D ∩ Set.range j) (j x) ⊆ Set.range j from
      (connectedComponentIn_subset _ _).trans Set.inter_subset_right),eq,single,Set.image_singleton]
end HodgeAtoms

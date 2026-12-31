module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graft_marks
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import TauCeti.Topology.ConnectedComponents
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
/-- At a node of the fixed core whose whole core lies on the left,
the inverse image of the fixed set on the right has only the attaching
point in its component through the mark. -/
theorem bigJFixed_arm_point {S Y : Scheme.{0}} {f : Y ⟶ S} {V : Over S}
    [Subsingleton V.left] (Z : Set Y) (y : V.left)
    {m l k : ℕ} (G : MarkedMapObject f V.hom m)
    (P : MarkedMapObject f V.hom l) (Q : MarkedMapObject f V.hom k)
    {a : Fin l} {b : Fin k} {e : OneNodeMarks a b ≃ Fin m} :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    ∀ c : OneNodeGlued a b e (fam P) (fam Q) (fam G),
      c.baseLeft = Iso.refl V → c.baseRight = Iso.refl V →
    let D := (G.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z
    let E := (Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z
    ∀ x : G.of.obj.curve.total,
    Set.range (P.of.obj.curve.marking a ≫ c.left) ⊆ connectedComponentIn D x →
      connectedComponentIn D x ⊆ Set.range c.left →
      connectedComponentIn E (Q.of.obj.curve.marking b y) = {Q.of.obj.curve.marking b y} := by
  intro fam c cl cr D E x node inside
  let i := P.of.obj.curve.marking a
  let j := Q.of.obj.curve.marking b
  have po : IsPushout i j c.left c.right := by
    have h := c.isPushout
    rw [cl,cr] at h
    change IsPushout (𝟙 _ ≫ i) (𝟙 _ ≫ j) _ _ at h
    rwa [Category.id_comp,Category.id_comp] at h
  have ci : IsClosedImmersion i :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (P.of.obj.curve.marking_comp_toBase _)
  have cj : IsClosedImmersion j :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (Q.of.obj.curve.marking_comp_toBase _)
  obtain ⟨cp,cq,sq,_⟩ := pushoutBasic_A4 (S := S) po
  have map : c.right ≫ G.of.obj.map ≫ pullback.fst _ _ = Q.of.obj.map ≫ pullback.fst _ _ := c.right_map
  have he : E = c.right ⁻¹' D := by
    unfold E D
    rw [← map]
    rfl
  have hn : c.right (j y) ∈ connectedComponentIn D x :=
    node ⟨y,congrArg (fun f : V.left ⟶ G.of.obj.curve.total => f y) po.w⟩
  have hj : j y ∈ E := by
    rw [he]
    exact connectedComponentIn_subset D x hn
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (mem_connectedComponentIn hj))
  intro z hz
  have hz' : c.right z ∈ connectedComponentIn D x := by
    rw [connectedComponentIn_eq hn]
    apply connectedComponentIn_mono _ (show c.right '' E ⊆ D from by
      rw [he]
      exact Set.image_preimage_subset _ _)
    exact c.right.continuous.continuousOn.image_connectedComponentIn_subset hj ⟨z,hz,rfl⟩
  have h : z ∈ c.right ⁻¹' Set.range c.left := inside hz'
  rw [← Stacks.Chow.range_eq_preimage_range_of_isPullback sq.flip] at h
  obtain ⟨w,rfl⟩ := h
  exact congrArg j (Subsingleton.elim w y)
end HodgeAtoms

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
/-- When the full output component lies on the left, the new attaching
input and all original inputs on that component lie in the corresponding
component on the reindexed left side. -/
theorem bigJFixed_graft_core {S Y : Scheme.{0}} {f : Y ⟶ S} {V : Over S} (Z : Set Y) (y : V.left)
    {m l k : ℕ} (G : MarkedMapObject f V.hom (m+1))
    (P : MarkedMapObject f V.hom (l+1+1)) (Q : MarkedMapObject f V.hom (k+1))
    {e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (m+1)}
    (out : e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m) :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    ∀ c : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q) (fam G),
      c.baseLeft = Iso.refl V → c.baseRight = Iso.refl V →
    let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
    let M := P.of.obj.reindex τ.toEmbedding
    let L := fun a => e (.inl (finSuccAboveEquiv (Fin.last _) a))
    let D := (G.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z
    let core := connectedComponentIn D (G.of.obj.curve.marking (Fin.last m) y)
    let E := (M.map ≫ pullback.fst _ _) ⁻¹' Z
    let sub := connectedComponentIn E (M.curve.marking (Fin.last (l+1)) y)
    Set.range (P.of.obj.curve.marking (Fin.last _) ≫ c.left) ⊆ core →
      core ⊆ Set.range c.left →
      M.curve.marking (Fin.last l).castSucc y ∈ sub ∧
      ∀ b : Fin m, G.of.obj.curve.marking b.castSucc y ∈ core →
        ∃ a : Fin (l+1), a ≠ Fin.last l ∧ L a = b.castSucc ∧ M.curve.marking a.castSucc y ∈ sub := by
  intro fam c cl cr τ M L D core E sub node inside
  obtain ⟨mark,keep,right,full,_⟩ := bigJFixed_graft_marks G P Q out c cl cr
  let i := P.of.obj.curve.marking (Fin.last _)
  let j := Q.of.obj.curve.marking (Fin.last _)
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
  have map : c.left ≫ G.of.obj.map ≫ pullback.fst _ _ = M.map ≫ pullback.fst _ _ := c.left_map
  have he : E = c.left ⁻¹' D := by
    unfold E D
    rw [← map]
    rfl
  have hz : c.left (M.curve.marking (Fin.last (l+1)) y) = G.of.obj.curve.marking (Fin.last m) y :=
    congrArg (fun f : V.left ⟶ G.of.obj.curve.total => f y) mark
  have eq : c.left '' sub = core := by
    unfold sub core
    rw [he,← hz]
    exact c.left.isClosedEmbedding.isInducing.image_connectedComponentIn_preimage (by rw [hz]; exact inside)
  have lift (x : M.curve.total) (h : c.left x ∈ core) : x ∈ sub := by
    rw [← eq] at h
    obtain ⟨z,hz,e⟩ := h
    exact c.left.isClosedEmbedding.injective e ▸ hz
  constructor
  · apply lift
    change c.left (P.of.obj.curve.marking (τ (Fin.last l).castSucc) y) ∈ core
    rw [Equiv.swap_apply_left]
    exact node ⟨y,rfl⟩
  intro b hb
  rcases full b with ⟨a,ne,ha⟩|⟨a,ha⟩
  · refine ⟨a,ne,ha,lift _ ?_⟩
    change (M.curve.marking a.castSucc ≫ c.left) y ∈ core
    rw [keep a ne,ha]
    exact hb
  · have ht : Q.of.obj.curve.marking a.castSucc y ∈ c.right ⁻¹' Set.range c.left := by
      apply inside
      change (Q.of.obj.curve.marking a.castSucc ≫ c.right) y ∈ core
      rw [right,ha]
      exact hb
    rw [← Stacks.Chow.range_eq_preimage_range_of_isPullback sq.flip] at ht
    exact (Set.disjoint_left.mp (Q.of.obj.curve.pairwise_disjoint_range (Fin.castSucc_ne_last a))
      ⟨y,rfl⟩ ht).elim
end HodgeAtoms

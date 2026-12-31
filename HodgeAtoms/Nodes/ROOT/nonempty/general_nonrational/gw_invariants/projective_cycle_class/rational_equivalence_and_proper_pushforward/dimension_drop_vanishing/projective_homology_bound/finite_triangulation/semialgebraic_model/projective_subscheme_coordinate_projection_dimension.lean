module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_dim_le
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension.projective_hermitian_chart_affine_model


@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The coordinate projections of the Hermitian image have empty interior in dimensions
greater than twice the dimension of the reduced projective scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension"]
theorem projective_subscheme_coordinate_projection_dimension (n : ℕ) (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsReduced W.left] [IsProjective W.hom] (j : W ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))
    [IsClosedImmersion j.left] (d : ℕ) (hd : topologicalKrullDim W.left = d) :
  let e : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ≃
      (Fin (n + 1) × Fin (n + 1) × Bool) := Fintype.equivFin _ |>.symm
  let A : Set (EuclideanSpace ℝ
      (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)))) :=
    Set.range (fun x : AlgebraicGeometry.Point ℂ W =>
      WithLp.toLp 2 (fun i => hermitianProjectiveEmbedding n (Point.map j x) (e i)))
  SemialgebraicDimLE (2 * d) A := by
  classical
  apply semialgebraicDimLE_of_semialgebraicDim_le _ _ _
    (projective_subscheme_semialgebraic_image n W j)
  let e : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ≃
      (Fin (n + 1) × Fin (n + 1) × Bool) := Fintype.equivFin _ |>.symm
  let f := fun (x : Point ℂ W) k => hermitianProjectiveEmbedding n (Point.map j x) (e k)
  let chart := fun i : Fin (n + 1) =>
    f '' {x | Point.map j x ∈ Set.range (ComplexProjectiveSpace.chartAffineComplexPointMap i)}
  have hcover : Set.range f = ⋃ i, chart i := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := ComplexProjectiveSpace.surjective_vectorToComplexPoint (Point.map j x)
      have hv' : v ∈ ⋃ i : Fin (n + 1), ComplexProjectiveSpace.nonzeroVectorChart i := by
        rw [ComplexProjectiveSpace.iUnion_nonzeroVectorChart]
        exact Set.mem_univ v
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv'
      refine Set.mem_iUnion.mpr ⟨i, x, ?_, rfl⟩
      refine ⟨ComplexProjectiveSpace.vectorChartToAffinePoint i
        (ComplexProjectiveSpace.toVectorChart i ⟨v, hi⟩), ?_⟩
      exact (ComplexProjectiveSpace.chartVectorToComplexPoint_eq i _).trans hv
    · intro hy
      obtain ⟨i, x, _, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨x, rfl⟩
  have hchart (i : Fin (n + 1)) :
      IsLocallyClosed (chart i) ∧
        TauCeti.semialgebraicDim (chart i) ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
    obtain ⟨hclosed, I, hI, ⟨g⟩⟩ := projective_hermitian_chart_affine_model n W j d hd.le i
    refine ⟨hclosed, le_trans ?_ (affine_complex_zero_locus_semialgebraicDim_le n d I hI)⟩
    have hrc : (fun x : Fin n → ℂ => Fin.append (fun k => (x k).re) (fun k => (x k).im)) =
        TauCeti.realCoords n := by
      funext x k
      refine Fin.addCases (fun a => ?_) (fun a => ?_) k
      · rw [Fin.append_left, TauCeti.realCoords_apply_castAdd]
      · rw [Fin.append_right, Fin.natAdd_eq_addNat, TauCeti.realCoords_apply_addNat]
    exact TauCeti.semialgebraicDim_le_of_isEmbedding
      (Topology.IsEmbedding.subtypeVal.comp g.isEmbedding) (by
        rintro _ ⟨x, rfl⟩
        simpa [hrc] using (g x).property)
  change TauCeti.semialgebraicDim (WithLp.toLp 2 ⁻¹' Set.range (WithLp.toLp 2 ∘ f)) ≤ _
  rw [Set.range_comp, Set.preimage_image_eq _ (WithLp.toLp_injective 2), hcover,
    TauCeti.semialgebraicDim_iUnion_of_isLocallyClosed (fun i => (hchart i).1)]
  exact iSup_le fun i => (hchart i).2

end HodgeAtoms

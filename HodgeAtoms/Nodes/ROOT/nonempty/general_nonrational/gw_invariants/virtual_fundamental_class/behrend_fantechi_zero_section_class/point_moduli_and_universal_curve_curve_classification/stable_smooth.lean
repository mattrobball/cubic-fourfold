module
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_family_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_count_eq_valence_add_numMarkings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- If every irreducible component of a pointed prestable curve over an algebraically closed
field has at least three special points, then its dual graph is stable. -/
theorem isStable_dualGraph_of_three_le_specialPointCount {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n)
    (h : ∀ (E : Set P.total) (hE : E ∈ irreducibleComponents P.total),
      3 ≤ specialPointCount P hE.1.genericPoint) : P.dualGraph.IsStable := by
  rw [TauCeti.DualGraph.isStable_iff]
  intro v
  obtain ⟨e, he, hcl⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K n P
  have hE := (e v).2
  have hEc : IsClosed (e v : Set P.total) := isClosed_of_mem_irreducibleComponents _ hE
  have hg1 : IsGenericPoint hE.1.genericPoint (e v : Set P.total) := by
    have h1 := hE.1.isGenericPoint_genericPoint_closure
    rwa [hEc.closure_eq] at h1
  have hg2 : IsGenericPoint ((P.total.singularLocus K).blowupToBase
      (P.total.dualGraphVertexEquiv P.markingPoint v).property.1.genericPoint)
      (e v : Set P.total) := by
    have h2 := (show IsGenericPoint _ _ from
      hcl (P.total.dualGraphVertexEquiv P.markingPoint v)).image
        (P.total.singularLocus K).blowupToBase.continuous
    rwa [← he v, hEc.closure_eq] at h2
  have h3 := h _ hE
  rw [specialPointCount_eq_valence_add_numMarkings P v (hg2.eq hg1)] at h3
  rw [TauCeti.DualGraph.logCanonicalDegree_def]
  omega

/-- A smooth prestable family of curves is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_one_of_prestableFamily {C T : Scheme.{u}} (π : C ⟶ T)
    [PrestableFamily π] [Smooth π] : SmoothOfRelativeDimension 1 π := by
  have h : SmoothOfRelativeDimension 1 (π.smoothLocus.ι ≫ π) := inferInstance
  have htop : π.smoothLocus = ⊤ := Scheme.Hom.smoothLocus_eq_top_iff.mpr inferInstance
  have hiso : IsIso π.smoothLocus.ι := by
    rw [htop, ← Scheme.topIso_hom]; infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ π).mp h

/-- A three-pointed prestable family of genus zero in which every component of every geometric
fibre has at least three special points is smooth. -/
theorem smooth_of_three_le_specialPointCount {T : Scheme.{u}} (C : PointedPrestableFamily T 3)
    (hG : Stack.GenusZero C.toBase)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T)
      (E : Set (C.pullback s).total) (hE : E ∈ irreducibleComponents (C.pullback s).total),
      3 ≤ specialPointCount (C.pullback s) hE.1.genericPoint) : Smooth C.toBase :=
  degreeZero_threePoint_family_smooth C hG fun K _ _ s =>
    isStable_dualGraph_of_three_le_specialPointCount (C.pullback s) (h K s)

end HodgeAtoms

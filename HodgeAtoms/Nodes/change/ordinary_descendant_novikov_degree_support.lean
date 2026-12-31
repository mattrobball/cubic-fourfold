module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.multilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient.api

@[expose] public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

/-- A fixed word of total cohomology insertions meets finitely many Novikov
gradings, even when the individual insertions are inhomogeneous. -/
@[blueprint "ordinary_descendant_novikov_degree_support"]
theorem ordinaryDescendantNovikovDegreeSupport (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    {J : Type*} [LinearOrder J] (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (power : J → ℕ) (odd : J → Bool)
    (compat : ∀ j r, insertion j r ≠ 0 → odd j = decide (r % 2 = 1)) (m : J →₀ ℕ) :
    (novikov_ring.actualNovikovGrading Y.over N ''
      Function.support (fun d => ordinaryRationalDescendantPotentialCoefficient Y insertion power odd compat d m)).Finite := by
  classical
  let W := m.toMultiset.toList.permutations.toFinset
  let val (w : List J) (e : Fin w.length → ℕ) : ℤ :=
    ((∑ i, e i : ℕ) : ℤ) - 2 * ((N : ℤ) + (w.length : ℤ) - 3 - ∑ i, (power (w.get i) : ℤ))
  have hfin : (⋃ w ∈ (W : Set (List J)), val w ''
      (Fintype.piFinset fun i => DFinsupp.support (insertion (w.get i)) :
        Finset (Fin w.length → ℕ))).Finite :=
    W.finite_toSet.biUnion fun w _ => (Finset.finite_toSet _).image _
  refine hfin.subset ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [Function.mem_support, ordinaryRationalDescendantPotentialCoefficient_eq] at hd
  -- Some word of the monomial has a nonzero correlator.
  have hword : ∃ w ∈ W, (descendantCorrelators Y w.length fun i => power (w.get i)).2 d
      (fun i => insertion (w.get i)) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hd ?_
    by_cases hr : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
    · exact descendantBulkCoefficient_of_repeated odd m _ hr
    · rw [descendantBulkCoefficient_eq_sum_words odd m _ hr]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => smul_eq_zero_of_right _ ?_)
      dsimp only
      split_ifs
      · rfl
      · exact mul_eq_zero_of_right _ (hall w hw)
  obtain ⟨w, hw, hne⟩ := hword
  -- By multilinearity some choice of homogeneous components has a nonzero correlator.
  obtain ⟨F, hF⟩ := descendantCorrelators_two_multilinear Y w.length
    (fun i => power (w.get i)) d
  have hx : (fun i => insertion (w.get i)) = fun i =>
      ∑ r ∈ DFinsupp.support (insertion (w.get i)),
        DirectSum.of _ r (insertion (w.get i) r) :=
    funext fun i => (DirectSum.sum_support_of (insertion (w.get i))).symm
  rw [← hF, hx, F.map_sum_finset] at hne
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [hF] at hne
  have hs : SmoothOfRelativeDimension N Y.structureMap := ‹SmoothOfRelativeDimension N Y.over.hom›
  have hp : IsProper (Y.over.left ↘ Spec (.of ℂ)) := (inferInstance : IsProper Y.over.hom)
  have hs' : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) := hs
  have hdeg := not_not.mp (mt (descendantCorrelators_eq_zero_of_homogeneous_degree Y N w.length
    (fun i => power (w.get i)) d e (fun i => insertion (w.get i) (e i))) hne)
  refine Set.mem_iUnion₂.mpr ⟨w, hw, e, he, ?_⟩
  rw [actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree]
  simp only [val]
  linarith

end HodgeAtoms

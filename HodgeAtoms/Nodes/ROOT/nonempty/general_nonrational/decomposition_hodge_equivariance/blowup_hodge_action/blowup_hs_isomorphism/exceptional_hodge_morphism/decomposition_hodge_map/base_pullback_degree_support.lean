module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_piece_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_restrictions_detect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Each `(p, q)` piece of the total Betti Hodge structure is supported in degree `p + q`. -/
@[blueprint "base_pullback_degree_support"]
theorem basePullbackDegreeSupport
    (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] (pq : ℤ × ℤ) :
    (smoothProjectiveBettiHodgeStructure X).piece pq ≤
      LinearMap.range
        ((DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint X)) i : Type))
          (pq.1 + pq.2).toNat).baseChange ℂ) := by
  classical
  -- Canonical pieces on integral schemes are supported in degree `p + q`.
  have hcanon : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom],
      (canonicalRationalHodgeStructure Y).piece pq ≤
        LinearMap.range
          ((DirectSum.lof ℚ ℕ
            (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) := by
    intro Y _ _ _ x hx
    by_cases hpq : 0 ≤ pq.1 ∧ 0 ≤ pq.2
    · have hpiece : (canonicalRationalHodgeStructure Y).piece pq =
          ((AlgebraicGeometry.ComplexPoint.hodgePiece Y pq.1 pq.2
            ((pq.1 + pq.2).toNat : ℤ)).map
            (DirectSum.lof ℂ ℕ
              (fun k => AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology Y (k : ℤ))
              (pq.1 + pq.2).toNat)).comap (totalBettiToDeRham Y) := if_pos hpq
      rw [hpiece] at hx
      obtain ⟨w, -, hw⟩ := hx
      have hmem : totalBettiToDeRham Y x ∈
          LinearMap.range ((totalBettiToDeRham Y).comp
            ((DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ)) := by
        rw [totalBettiToDeRham_degree_range]
        exact ⟨w, hw⟩
      obtain ⟨v, hv⟩ := hmem
      refine ⟨v, (totalBettiToDeRham_bijective Y).1 ?_⟩
      rw [← hv]
      rfl
    · have hpiece : (canonicalRationalHodgeStructure Y).piece pq = ⊥ := if_neg hpq
      rw [hpiece, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
  rw [smoothProjectiveBettiHodgeStructure_piece]
  intro x hx
  -- The degree-`(p+q)` reconstruction of `x`.
  have hrestrict : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (hO : IsOpenImmersion i.left) (hC : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom)
      (hP : IsProjective Y.hom),
      letI := hI
      letI := hS
      letI := hP
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) x ∈
        LinearMap.range
          ((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) := by
    intro Y i hO hC hI hS hP
    letI := hI
    letI := hS
    letI := hP
    exact hcanon Y (componentwiseBettiPiece_le_restriction X pq Y i hO hC hI hS hP hx)
  -- Restriction commutes with taking, and reconstructing from, the degree component.
  have hcomm : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))),
      ((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ)
        (((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ)
          (((DirectSum.component ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ) z)) =
        ((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ)
          (((DirectSum.component ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ)
            (((DirectSum.lmap (fun k : ℕ =>
                cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) z)) := by
    intro Y i z
    have hr1 : (DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))) ∘ₗ
        (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
          (pq.1 + pq.2).toNat) =
        (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
          (pq.1 + pq.2).toNat) ∘ₗ
        (cohomologyMap ℚ (pq.1 + pq.2).toNat (TopCat.ofHom (Point.continuousMap i))) := by
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
    have hr2 : (cohomologyMap ℚ (pq.1 + pq.2).toNat
          (TopCat.ofHom (Point.continuousMap i))) ∘ₗ
        (DirectSum.component ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
          (pq.1 + pq.2).toNat) =
        (DirectSum.component ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
          (pq.1 + pq.2).toNat) ∘ₗ
        (DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))) := by
      apply DirectSum.linearMap_ext
      intro k
      apply LinearMap.ext
      intro y
      by_cases hk : k = (pq.1 + pq.2).toNat
      · subst hk
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.component.lof_self]
      · simp [DirectSum.component.of, hk]
    have hcomp1 : ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) ∘ₗ
          ((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) =
        ((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) ∘ₗ
          ((cohomologyMap ℚ (pq.1 + pq.2).toNat
            (TopCat.ofHom (Point.continuousMap i))).baseChange ℂ) := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hr1]
    have hcomp2 : ((cohomologyMap ℚ (pq.1 + pq.2).toNat
            (TopCat.ofHom (Point.continuousMap i))).baseChange ℂ) ∘ₗ
          ((DirectSum.component ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) =
        ((DirectSum.component ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) ∘ₗ
          ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hr2]
    calc ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ)
          (((DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ)
            (((DirectSum.component ℚ ℕ
                (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
                (pq.1 + pq.2).toNat).baseChange ℂ) z))
        = ((DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ)
            (((cohomologyMap ℚ (pq.1 + pq.2).toNat
              (TopCat.ofHom (Point.continuousMap i))).baseChange ℂ)
              (((DirectSum.component ℚ ℕ
                  (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
                  (pq.1 + pq.2).toNat).baseChange ℂ) z)) := by
          have e := LinearMap.congr_fun hcomp1
            (((DirectSum.component ℚ ℕ
                (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
                (pq.1 + pq.2).toNat).baseChange ℂ) z)
          simpa [LinearMap.comp_apply] using e
      _ = ((DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
              (pq.1 + pq.2).toNat).baseChange ℂ)
            (((DirectSum.component ℚ ℕ
                (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
                (pq.1 + pq.2).toNat).baseChange ℂ)
              (((DirectSum.lmap (fun k : ℕ =>
                  cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) z)) := by
          congr 1
          have e := LinearMap.congr_fun hcomp2 z
          simpa [LinearMap.comp_apply] using e
  have hproj_incl : ∀ (Y : Over (Spec (CommRingCat.of ℂ)))
      (w : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint Y)) (pq.1 + pq.2).toNat : Type)),
      ((DirectSum.component ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
          (pq.1 + pq.2).toNat).baseChange ℂ)
        (((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) w) = w := by
    intro Y w
    have hcomp : ((DirectSum.component ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) ∘ₗ
          ((DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, DirectSum.component_comp_lof_same,
        LinearMap.baseChange_id]
    have hx := LinearMap.congr_fun hcomp w
    simpa [LinearMap.comp_apply] using hx
  have hu : x -
      ((DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
          (pq.1 + pq.2).toNat).baseChange ℂ)
        (((DirectSum.component ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
            (pq.1 + pq.2).toNat).baseChange ℂ) x) = 0 := by
    refine componentwiseBettiRestrictionsDetect X _ ?_
    intro Y i hO hC hI hS hP
    letI := hI
    letI := hS
    letI := hP
    obtain ⟨w, hw⟩ := hrestrict Y i hO hC hI hS hP
    rw [map_sub, sub_eq_zero, hcomm Y i x, ← hw, hproj_incl]
  refine ⟨((DirectSum.component ℚ ℕ
      (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
      (pq.1 + pq.2).toNat).baseChange ℂ) x, ?_⟩
  exact (sub_eq_zero.mp hu).symm

end HodgeAtoms

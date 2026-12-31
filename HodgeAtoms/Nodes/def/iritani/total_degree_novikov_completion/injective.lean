module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import TauCeti.RingTheory.NovikovSeries.Basic

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms

/-- When the coefficient grading is internal, the total-degree Novikov
completion maps injectively to energy-finite Novikov series: the homogeneous
components lie in distinct grading pieces at every exponent. -/
theorem totalDegreeNovikovToSeries_injective {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] {energy : M →+ ℝ} {grading : ℤ → Submodule K R}
    {curveDegree : M →+ ℤ} [SetLike.GradedMonoid grading]
    (hG : DirectSum.IsInternal grading) :
    Function.Injective (totalDegreeNovikovToSeries energy grading curveDegree) := by
  classical
  have key : ∀ x : totalDegreeNovikovCompletion energy grading curveDegree,
      totalDegreeNovikovToSeries energy grading curveDegree x = 0 → x = 0 := by
    intro x hx
    have hseries : (totalDegreeNovikovToSeries energy grading curveDegree) x =
        ∑ w' ∈ DFinsupp.support x, ((DirectSum.component K ℤ
          (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1) :=
      totalDegreeNovikovCompletion.toSeries_eq_sum_support x
    have hcoeffsum : ∀ q, (totalDegreeNovikovToSeries energy grading curveDegree x).coeff q =
        ∑ w' ∈ DFinsupp.support x,
          ((DirectSum.component K ℤ
            (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q := by
      intro q
      rw [hseries, TauCeti.NovikovSeries.coeff_sum]
    apply totalDegreeNovikovCompletion.ext
    intro d
    have hcomp : DirectSum.component K ℤ
        (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d x = 0 := by
      apply Subtype.ext
      apply TauCeti.NovikovSeries.ext
      intro q
      have hterm : ∀ w', ((DirectSum.component K ℤ
            (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q ∈
          grading (w' - curveDegree q) :=
        fun w' => (DirectSum.component K ℤ
          (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).2 q
      by_cases hd : d ∈ DFinsupp.support x
      · let eGH := LinearEquiv.ofBijective (DirectSum.coeLinearMap grading) hG
        have hdecomp : (eGH.symm (∑ w' ∈ DFinsupp.support x,
            ((DirectSum.component K ℤ
              (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q)
            (d - curveDegree q) : R) = 0 := by
          rw [← hcoeffsum q, hx, TauCeti.NovikovSeries.coeff_zero, map_zero, DirectSum.zero_apply, Submodule.coe_zero]
        rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum] at hdecomp
        have hsymm : ∀ w', eGH.symm
            (((DirectSum.component K ℤ
              (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q) =
            DirectSum.of (fun k => ↥(grading k)) (w' - curveDegree q)
              ⟨((DirectSum.component K ℤ
                (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q,
                hterm w'⟩ := by
          intro w'
          apply eGH.injective
          rw [eGH.apply_symm_apply]
          exact (DirectSum.coeLinearMap_of grading (w' - curveDegree q)
            ⟨((DirectSum.component K ℤ
              (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1).coeff q,
              hterm w'⟩).symm
        rw [Finset.sum_eq_single d] at hdecomp
        · rw [hsymm d, DirectSum.of_eq_same] at hdecomp
          simpa using hdecomp
        · intro w' _ hne
          rw [hsymm w', DirectSum.of_eq_of_ne (w' - curveDegree q) (d - curveDegree q) _
            (by omega), Submodule.coe_zero]
        · intro hnot; exact absurd hd hnot
      · have hd0 : DirectSum.component K ℤ
            (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d x = 0 := by
          exact DFinsupp.notMem_support_iff.mp hd
        rw [hd0]
    exact hcomp.trans (totalDegreeNovikovCompletion.component_zero d).symm
  intro a b hab
  have h := key (a - b) (by rw [map_sub, hab, sub_self])
  exact sub_eq_zero.mp h

end HodgeAtoms

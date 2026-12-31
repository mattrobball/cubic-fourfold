module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.global_fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.incidence_zero_ideal_of_test_points

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The pullback of the universal incidence ideal along the section at `x` is the incidence
zero ideal of the specialized matrices. -/
theorem universalIncidenceIdeal_comap_sectionAt_eq
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ) :
    (universalIncidenceIdeal a b F hhom).comap (univSectionAt a b x) =
      incidenceZeroIdeal a b F hhom
        (fun i j => x (Sum.inl (i, j)))
        (fun j l => x (Sum.inr (j, l))) := by
  apply incidence_zero_ideal_of_test_points a b F hhom
    (fun i j => x (Sum.inl (i, j)))
    (fun j l => x (Sum.inr (j, l)))
    (universalIncidenceIdeal a b F hhom) (univSectionAt a b x)
  intro A _ _ u v hu hv w
  let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
    pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
  change (∃ h : Spec (CommRingCat.of A) ⟶
      (universalIncidenceIdeal a b F hhom).subscheme,
      h ≫ (universalIncidenceIdeal a b F hhom).subschemeι = p ≫ univSectionAt a b x) ↔
    ∀ k : Fin 4,
      (MvPolynomial.aeval (R := ℂ)
        (fun l : Fin 6 =>
          Polynomial.C (∑ i, algebraMap ℂ A (x (Sum.inl (i, l))) * u i) +
            Polynomial.C (∑ i, algebraMap ℂ A (x (Sum.inr (i, l))) * v i) *
              Polynomial.X) F : Polynomial A).coeff k = 0
  rw [exists_lift_subscheme_iff_comap_eq_bot]
  rw [universalIncidenceIdeal_comap_sectionAt a b F hhom x u v hu hv w]

end

end HodgeAtoms

end

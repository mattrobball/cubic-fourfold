module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

/-- An ideal sheaf lies in the incidence zero ideal exactly when every coordinate point at which the
four coefficients vanish kills it. -/
theorem le_incidenceZeroIdeal_iff (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (J : (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).IdealSheafData) :
    J ≤ incidenceZeroIdeal a b F hF M N ↔
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
        (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
        (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
            (standardProjectiveO1 a).1.hom =
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
            (standardProjectiveO1 b).1.hom),
        (∀ k : Fin 4,
          (aeval (fun j : Fin 6 =>
              Polynomial.C (∑ i, algebraMap ℂ A (M i j) * u i) +
                Polynomial.C (∑ i, algebraMap ℂ A (N i j) * v i) * Polynomial.X) F :
            Polynomial A).coeff k = 0) →
        J ≤ (pullback.lift
          (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w).ker := by
  unfold incidenceZeroIdeal
  exact ⟨fun h A i₁ i₂ u v hu hv w hk =>
      h.trans ((iInf_le _ A).trans ((iInf_le _ i₁).trans ((iInf_le _ i₂).trans
        ((iInf_le _ u).trans ((iInf_le _ v).trans ((iInf_le _ hu).trans ((iInf_le _ hv).trans
          ((iInf_le _ w).trans (iInf_le _ hk))))))))),
    fun h => le_iInf fun A => le_iInf fun i₁ => le_iInf fun i₂ => le_iInf fun u => le_iInf fun v =>
      le_iInf fun hu => le_iInf fun hv => le_iInf fun w => le_iInf fun hk => h A u v hu hv w hk⟩

end HodgeAtoms

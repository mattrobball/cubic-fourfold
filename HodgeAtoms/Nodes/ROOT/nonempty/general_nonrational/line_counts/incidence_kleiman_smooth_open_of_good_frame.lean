module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_locus_open

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Smoothness of one zero-dimensional incidence fiber persists on a principal polynomial
neighborhood of its matrix parameters. -/
@[blueprint "incidence_kleiman_smooth_open_of_good_frame"]
theorem incidence_kleiman_smooth_open_of_good_frame
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (a b : ℕ) (hab : a + b = 4)
    (M₀ : Matrix (Fin (a + 1)) (Fin 6) ℂ)
    (N₀ : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hRows₀ : LinearIndependent ℂ (Sum.elim M₀.row N₀.row))
    (hSmooth₀ : AlgebraicGeometry.SmoothOfRelativeDimension 0
      (((incidenceZeroIdeal a b F hhom M₀ N₀).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom))) :
    ∃ D₁ : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ,
      D₁ ≠ 0 ∧
        MvPolynomial.eval (Sum.elim (fun p ↦ M₀ p.1 p.2) (fun p ↦ N₀ p.1 p.2)) D₁ ≠ 0 ∧
        ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
          MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) D₁ ≠ 0 →
          LinearIndependent ℂ (Sum.elim M.row N.row) →
          AlgebraicGeometry.SmoothOfRelativeDimension 0
            (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
              (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom)) := by
  classical
  let x₀ : ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) → ℂ :=
    Sum.elim (fun p ↦ M₀ p.1 p.2) (fun p ↦ N₀ p.1 p.2)
  obtain ⟨S, hOpen⟩ := incidence_kleiman_smooth_locus_open F hhom a b hab
  have hGood₀ := And.intro hRows₀ hSmooth₀
  obtain ⟨D₁, hD₁S, hD₁₀⟩ := (hOpen x₀).mp hGood₀
  have hD₁ : D₁ ≠ 0 := ne_zero_of_map (f := MvPolynomial.eval x₀) hD₁₀
  refine ⟨D₁, hD₁, hD₁₀, ?_⟩
  intro M N hEval hRows
  let x : ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) → ℂ :=
    Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)
  have hGood := (hOpen x).mpr ⟨D₁, hD₁S, hEval⟩
  exact hGood.2

end HodgeAtoms

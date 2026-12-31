module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_independence_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_smooth_zero_dim_finite_reduced
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- General position for line incidences on a smooth cubic fourfold. Let `F` be a cubic form in
six variables over `ℂ` cutting out a smooth cubic fourfold `X ⊂ P⁵`, and let `a + b = 4`. Outside
the zero set of a nonzero polynomial `D` in the entries of `(M, N)`, the rows of `M` and `N` are
linearly independent taken together (so they span disjoint linear subspaces `A ≅ P^a`,
`B ≅ P^b` of `P⁵`), and the incidence zero scheme `Z ⊂ A × B` of pairs of points whose joining
line lies in `X` is finite and reduced. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_general_position"]
theorem incidence_general_position
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (a b : ℕ) (hab : a + b = 4) :
    ∃ D : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ, D ≠ 0 ∧
      ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
        MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) D ≠ 0 →
        LinearIndependent ℂ (Sum.elim M.row N.row) ∧
        Finite (incidenceZeroIdeal a b F hhom M N).subscheme ∧
        IsReduced (incidenceZeroIdeal a b F hhom M N).subscheme := by
  obtain ⟨D₀, hD₀, hA⟩ := incidence_independence_polynomial a b hab
  obtain ⟨D₁, hD₁, hC⟩ :=
    incidence_kleiman_smooth F hF hhom hSmooth a b hab
  refine ⟨D₀ * D₁, mul_ne_zero hD₀ hD₁, fun M N hMN => ?_⟩
  rw [map_mul] at hMN
  obtain ⟨h0, h1⟩ := mul_ne_zero_iff.mp hMN
  have hindep : LinearIndependent ℂ (Sum.elim M.row N.row) := hA M N h0
  refine ⟨hindep, ?_, ?_⟩
  · -- finiteness via smooth of relative dimension 0 plus properness
    haveI : IsProper (CategoryTheory.Limits.pullback.fst _ _ ≫
        (standardProjectiveO1 a).1.hom) :=
      standardProjectivePair_isProper a b
    haveI : IsClosedImmersion (incidenceZeroIdeal a b F hhom M N).subschemeι :=
      inferInstance
    have hProperι : IsProper (incidenceZeroIdeal a b F hhom M N).subschemeι :=
      ((IsClosedImmersion.iff_isProper_and_mono _).mp inferInstance).1
    haveI : IsProper (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫
          (standardProjectiveO1 a).1.hom)) :=
      IsProper.comp_iff.mpr hProperι
    haveI : SmoothOfRelativeDimension 0 (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫
          (standardProjectiveO1 a).1.hom)) := hC M N h1 hindep
    let f := (incidenceZeroIdeal a b F hhom M N).subschemeι ≫
      (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom)
    have : IsFinite f := (incidence_smooth_zero_dim_finite_reduced _ f).1
    have : Finite (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := by
      change Finite (PrimeSpectrum ℂ)
      infer_instance
    apply Set.finite_univ_iff.mp
    simpa only [Set.preimage_univ] using f.finite_preimage (Set.finite_univ :
      (Set.univ : Set (AlgebraicGeometry.Spec (CommRingCat.of ℂ))).Finite)
  · -- reducedness via the same smooth zero-dimensionality
    haveI : IsProper (CategoryTheory.Limits.pullback.fst _ _ ≫
        (standardProjectiveO1 a).1.hom) :=
      standardProjectivePair_isProper a b
    haveI : IsClosedImmersion (incidenceZeroIdeal a b F hhom M N).subschemeι :=
      inferInstance
    have hProperι : IsProper (incidenceZeroIdeal a b F hhom M N).subschemeι :=
      ((IsClosedImmersion.iff_isProper_and_mono _).mp inferInstance).1
    haveI : IsProper (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫
          (standardProjectiveO1 a).1.hom)) :=
      IsProper.comp_iff.mpr hProperι
    haveI : SmoothOfRelativeDimension 0 (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫
          (standardProjectiveO1 a).1.hom)) := hC M N h1 hindep
    exact (incidence_smooth_zero_dim_finite_reduced
      (incidenceZeroIdeal a b F hhom M N).subscheme
      (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
        (CategoryTheory.Limits.pullback.fst _ _ ≫
          (standardProjectiveO1 a).1.hom))).2

end HodgeAtoms

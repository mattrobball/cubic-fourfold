module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_open_of_good_frame

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic `F` over `ℂ` with smooth hypersurface and `a + b = 4`,
there is a nonzero polynomial `D₁` in the matrix entries of `M` and `N`. Where `D₁` is
nonzero and the combined rows are linearly independent, the incidence zero scheme over
`Spec ℂ` is smooth of relative dimension zero, allowing the empty scheme.

Kleiman's Theorem 2 applies to the diagonal `GL₆` action on the open complement of the
diagonal in `P⁵ × P⁵`. The transpose of the stacked matrices gives the translating frame. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth"]
theorem incidence_kleiman_smooth
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (a b : ℕ) (hab : a + b = 4) :
    ∃ D₁ : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ, D₁ ≠ 0 ∧
      ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
        MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) D₁ ≠ 0 →
        LinearIndependent ℂ (Sum.elim M.row N.row) →
        AlgebraicGeometry.SmoothOfRelativeDimension 0
          (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
            (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom)) := by
  obtain ⟨M₀, N₀, hRows₀, hSmooth₀⟩ :=
    incidence_kleiman_smooth_exists_frame F hF hhom hSmooth a b hab
  obtain ⟨D₁, hD₁, _hAt₀, hGood⟩ :=
    incidence_kleiman_smooth_open_of_good_frame F hhom a b hab M₀ N₀ hRows₀ hSmooth₀
  exact ⟨D₁, hD₁, hGood⟩

end HodgeAtoms

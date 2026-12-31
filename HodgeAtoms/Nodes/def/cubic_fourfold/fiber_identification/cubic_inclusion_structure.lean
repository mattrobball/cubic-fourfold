module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic `G`, the closed immersion of `H_G = Proj(R/(G))` into
`ℙ⁵_ℂ = Proj(R)`, followed by the structure morphism of `ℙ⁵_ℂ` to `Spec ℂ`, is the structure
morphism of `H_G`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.cubic_inclusion_structure"]
theorem cubicHypersurfaceInclusion_comp_structure (G : MvPolynomial (Fin 6) ℂ) (hG : G ≠ 0)
    (hhomG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    cubicHypersurfaceInclusion G hG hhomG ≫
        (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom =
      («def.parameter_space_of_cubics.cubic_hypersurface» G hG hhomG).1.hom := by
  obtain ⟨a, ha⟩ := cubicAmbientProjectiveSpaceComparison
  simpa only [ha, relativeProjOverComplex, Over.mk_hom, Proj.toSpecCoeff_def] using
    cubicHypersurfaceStructureMapFactorization G hG hhomG a ha

end HodgeAtoms

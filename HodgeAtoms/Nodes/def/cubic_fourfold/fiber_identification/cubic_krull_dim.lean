module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If `F` is a nonzero homogeneous cubic in six variables over `ℂ` and `H_F = Proj(R/(F))` is
smooth over `ℂ`, then the underlying space of `H_F` has topological Krull dimension `4`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.cubic_krull_dim"]
theorem cubicHypersurface_krullDim_four (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    topologicalKrullDim («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left =
      (4 : WithBot ℕ∞) := by
  have hrel := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have hirr := «def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible»
    F hF hhom hsmooth
  have hne : Nonempty («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
    hirr.toNonempty
  have hH : topologicalKrullDim («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left =
      ((4 : ℕ) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom
  simpa using hH

end HodgeAtoms

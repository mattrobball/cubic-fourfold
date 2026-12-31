module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- A smooth cubic hypersurface `X = Proj(R/(F))` is integral, its canonical map to
`P^5_C` is a closed immersion, and its structure morphism to `Spec C` is projective. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral"]
theorem cubicHypersurface_isIntegral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    AlgebraicGeometry.IsIntegral («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left ∧
      IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) ∧
      IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := by
  refine ⟨?_, cubicHypersurfaceInclusion_isClosedImmersion F hF hhom,
    cubicHypersurface_isProjective F hF hhom hsmooth⟩
  have : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := hsmooth
  have : AlgebraicGeometry.IsReduced («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
    isReduced_of_smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom
  have : IrreducibleSpace («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
    «def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible»
      F hF hhom hsmooth
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end HodgeAtoms

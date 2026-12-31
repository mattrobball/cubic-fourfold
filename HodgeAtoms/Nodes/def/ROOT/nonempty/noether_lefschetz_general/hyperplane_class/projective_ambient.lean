module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms


@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.structure_map_equality"]
theorem cubicHypersurfaceStructureMapFactorization
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≅
      ProjectiveSpace (Fin 6) (Spec (.of ℂ)))
    (he : e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0)))) :
    cubicHypersurfaceInclusion F hF hhom ≫ e.hom ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) =
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := by
  have hi : cubicHypersurfaceInclusion F hF hhom =
      (scheme_hypersurface_subscheme _
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) F 3 hhom).ι := by
    rw [scheme_hypersurface_subscheme_ι_eq_proj_map] <;> rfl
  rw [cubicHypersurface_structureMap_eq, hi, he, Proj.toSpecCoeff_def]
  rfl


end HodgeAtoms

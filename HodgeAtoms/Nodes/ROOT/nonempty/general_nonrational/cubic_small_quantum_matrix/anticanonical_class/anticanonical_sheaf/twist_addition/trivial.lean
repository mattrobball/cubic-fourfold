module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory TauCeti

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic in six variables, the zero twist on the canonical
cubic hypersurface is the structure sheaf: the pullback of the native projective
zero twist is isomorphic to the structure sheaf of the hypersurface. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial"]
theorem cubicHypersurface_zero_twist_is_structure_sheaf
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    Nonempty
      ((Scheme.Modules.pullback i).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ)) ≅
        SheafOfModules.unit X.ringCatSheaf) := by
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  change Nonempty
    ((Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ)) ≅
      SheafOfModules.unit X.ringCatSheaf)
  let e := Classical.choice
    (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist».1)
  exact ⟨(Scheme.Modules.pullback i).mapIso e ≪≫ Scheme.Modules.pullbackObjUnitIso i⟩

end HodgeAtoms

end

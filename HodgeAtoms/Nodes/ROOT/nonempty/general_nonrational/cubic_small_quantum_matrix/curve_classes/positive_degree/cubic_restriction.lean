module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.cubic_restriction"]
theorem positiveDegreeCubicRestriction :
    (∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
        (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (hSmooth : Smooth
          («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom),
      let X := ((«def.cubic_fourfold» F hF hhom hSmooth).2.1).left
      let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
      IsClosedImmersion i ∧
      TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
        (HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth) ∧
      HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth =
        (Scheme.Modules.pullback i).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)) := by
  intro F hF hhom hSmooth
  constructor
  · exact HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  constructor
  · dsimp [HodgeAtoms.restrictedSerreBundle]
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
      (f := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
      (M := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)
      (hM := HodgeAtoms.projectiveSpaceTwistInvertible 1)
  · rfl

end HodgeAtoms

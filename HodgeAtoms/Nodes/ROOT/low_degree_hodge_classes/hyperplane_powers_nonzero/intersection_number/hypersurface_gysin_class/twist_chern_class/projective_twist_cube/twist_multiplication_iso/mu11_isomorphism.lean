module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu21_isomorphism.child1
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».serre_twist_multiplication_public.serreTwistMultiplication

public section

noncomputable section

open AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical multiplication map from the tensor square of the degree-one
Serre twist to the degree-two Serre twist on `Proj ℂ[x₀,…,x₅]` is an isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism"]
theorem mu11_isomorphism :
    CategoryTheory.IsIso
      (@HodgeAtoms.serreTwistMultiplication
        (MvPolynomial (Fin 6) ℂ) _ _ _ _
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        MvPolynomial.gradedAlgebra (1 : ℤ) (1 : ℤ)) := by
  classical
  let U : Fin 6 → (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens :=
    fun i ↦ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)
  have hU : TopologicalSpace.IsOpenCover U := TopologicalSpace.IsOpenCover.mk
    (by simpa [U] using proj_mvPolynomial_iSup_basicOpen_X_eq_top)
  apply (Scheme.Modules.isIso_iff_of_isOpenCover hU _).2
  intro i
  exact (CategoryTheory.NatIso.isIso_map_iff
      (Scheme.Modules.restrictFunctorIsoPullback (U i).ι) _).mp
    (proj_mvPolynomial_serreTwistMultiplication_restrict_basicOpen_X_isIso 1 1 i)

end

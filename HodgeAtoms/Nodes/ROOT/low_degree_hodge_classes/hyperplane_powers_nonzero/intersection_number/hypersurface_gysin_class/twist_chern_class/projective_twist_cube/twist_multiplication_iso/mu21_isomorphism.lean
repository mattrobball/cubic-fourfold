module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu21_isomorphism.child1
public import HodgeAtoms.Nodes.«def».serre_twist_multiplication_public.serreTwistMultiplication

public section

noncomputable section

open CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The native multiplication map from the second and first Serre twists on
`Proj ℂ[x₀,…,x₅]` is an isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu21_isomorphism"]
theorem proj_mvPolynomial_mu21_isIso :
    IsIso (HodgeAtoms.serreTwistMultiplication
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (2 : ℤ) (1 : ℤ)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let U : Fin 6 → (AlgebraicGeometry.Proj 𝒜).Opens := fun i => AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X i)
  have hcover : TopologicalSpace.IsOpenCover U := by
    change (⨆ i, U i) = ⊤
    exact proj_mvPolynomial_iSup_basicOpen_X_eq_top
  apply (AlgebraicGeometry.Scheme.Modules.isIso_iff_of_isOpenCover hcover _).2
  intro i
  exact (NatIso.isIso_map_iff
      (AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback (U i).ι) _).mp
    (proj_mvPolynomial_serreTwistMultiplication_restrict_basicOpen_X_isIso 2 1 i)

end

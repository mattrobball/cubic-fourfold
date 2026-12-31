module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu21_isomorphism

public section

noncomputable section

open CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the native local-fraction sheaves on `Proj ℂ[x₀,…,x₅]`, the canonical
composite of the degree-one multiplication map tensored on the right with the
identity and the `(2,1)` multiplication map is an isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso"]
theorem proj_mvPolynomial_twist_cube_mu_isIso :
    IsIso
      ((TauCeti.SheafOfModules.tensorProductCongrLeft
          (AlgebraicGeometry.Proj
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).sheaf
          (@CategoryTheory.asIso _ _ _ _
            (HodgeAtoms.serreTwistMultiplication
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (1 : ℤ) (1 : ℤ))
            mu11_isomorphism)).hom ≫
        HodgeAtoms.serreTwistMultiplication
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (2 : ℤ) (1 : ℤ)) := by
  exact IsIso.comp_isIso' (Iso.isIso_hom _) proj_mvPolynomial_mu21_isIso

end

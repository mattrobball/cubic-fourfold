module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial

public section

open Polynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- The tensor-polynomial equivalence sends `a ⊗ 1` to the constant polynomial `C a`. -/
theorem tensorPolynomialEquiv_tmul_one (L : Type*) [CommRing L] [Algebra ℂ L] (a : L) :
    tensorPolynomialEquiv L (a ⊗ₜ[ℂ] (1 : Polynomial ℂ)) = Polynomial.C a := by
  unfold tensorPolynomialEquiv
  dsimp only
  change (Algebra.TensorProduct.lift (AlgHom.mk' (Polynomial.C : L →+* Polynomial L) _)
    (Polynomial.mapAlg ℂ L) (fun _ _ => Commute.all _ _))
      (a ⊗ₜ[ℂ] (1 : Polynomial ℂ)) = Polynomial.C a
  rw [Algebra.TensorProduct.lift_tmul]
  simp [Polynomial.mapAlg_eq_map, Polynomial.map_one]

/-- The tensor-polynomial equivalence sends `1 ⊗ X` to the variable `X`. -/
theorem tensorPolynomialEquiv_one_X (L : Type*) [CommRing L] [Algebra ℂ L] :
    tensorPolynomialEquiv L ((1 : L) ⊗ₜ[ℂ] Polynomial.X) = Polynomial.X := by
  unfold tensorPolynomialEquiv
  dsimp only
  change (Algebra.TensorProduct.lift (AlgHom.mk' (Polynomial.C : L →+* Polynomial L) _)
    (Polynomial.mapAlg ℂ L) (fun _ _ => Commute.all _ _))
      ((1 : L) ⊗ₜ[ℂ] Polynomial.X) = Polynomial.X
  rw [Algebra.TensorProduct.lift_tmul]
  simp [Polynomial.mapAlg_eq_map, Polynomial.map_X]

end HodgeAtoms

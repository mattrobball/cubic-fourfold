module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial TensorProduct
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeAtoms

/-- Scalar extension of a rational multilinear form, written in a basis of the scalar-extended
module. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists.scalar_extension"]
noncomputable def formStabilizerScalarExtension {n : ℕ} {H : Type*}
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ)
    (K : Type) [Field K] [Algebra ℚ K] :
    MultilinearMap (RingHom.id K) (fun _ : Fin n => K ⊗[ℚ] H) K :=
  ∑ a : Fin n → Fin (Module.finrank ℚ H),
    (MultilinearMap.mkPiRing K (Fin n)
      (algebraMap ℚ K (F fun j => Module.finBasis ℚ H (a j)))).compLinearMap
      (fun j => (Algebra.TensorProduct.basis K (Module.finBasis ℚ H)).coord (a j))









end HodgeAtoms



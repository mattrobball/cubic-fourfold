module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import all HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
import all HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api

/-!
# The symbol of a homogeneous element of the extended Rees algebra
-/

public section

namespace HodgeAtoms.extendedReesAlgebra

open LaurentPolynomial

variable {R : Type*} [CommRing R] (J : Ideal R)

/-- The symbol of `x · t⁻ⁿ`, for `x ∈ J ^ n`, is the class of `x` in degree `n`. -/
theorem symbol_of_eq_C_mul_T (n : ℕ) (x : ↥(J ^ n)) (f : extendedReesAlgebra J)
    (hf : (f : R[T;T⁻¹]) = C x.1 * T (-(n : ℤ))) :
    symbol J f = Ideal.AssociatedGraded.mk J n x := by
  have heq : invertEquiv J f = ⟨C x.1 * T (n : ℤ),
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simp)⟩ := by
    apply Subtype.ext
    change invert (f : R[T;T⁻¹]) = _
    rw [hf, map_mul, invert_C, invert_T, neg_neg]
  change Ideal.extendedReesAlgebra.toAssociatedGraded J (invertEquiv J f) = _
  rw [heq]
  exact Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast J x.2

end HodgeAtoms.extendedReesAlgebra

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial

universe u

/-- On the chart of an affine open `W`, the symbol of `x · t⁻ⁿ` for `x ∈ I(W) ^ n` is the class of `x`
in degree `n`. -/
theorem Scheme.IdealSheafData.extReesSymbol_of_eq_C_mul_T {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) (n : ℕ) (x : ↥(I.ideal ⟨W.1, W.2⟩ ^ n))
    (f : extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩))
    (hf : (f : Γ(X, W.1)[T;T⁻¹]) = C x.1 * T (-(n : ℤ))) :
    ((Scheme.IdealSheafData.extReesSymbol I).app (op W)).hom f =
      Ideal.AssociatedGraded.mk (I.ideal ⟨W.1, W.2⟩) n x :=
  extendedReesAlgebra.symbol_of_eq_C_mul_T _ n x f hf

end HodgeAtoms

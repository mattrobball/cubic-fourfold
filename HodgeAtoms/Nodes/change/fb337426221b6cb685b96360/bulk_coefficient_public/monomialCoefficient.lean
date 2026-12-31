module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkBasis
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)



/-- The coefficient in `E` of an ordered bulk monomial of an element of `E ⊗ ℂ[b]`. -/
@[blueprint "bulk_monomial_coefficient"]
def monomialCoefficient (E : Type) [AddCommGroup E] [Module ℂ E] (μ : BulkIndex d) :
    (E ⊗[ℂ] ConeBulkSuperPoly ℂ d) →ₗ[ℂ] E :=
  (TensorProduct.rid ℂ E).toLinearMap ∘ₗ LinearMap.lTensor E ((bulkBasis d).coord μ)






end HodgeAtoms.FormalLoop

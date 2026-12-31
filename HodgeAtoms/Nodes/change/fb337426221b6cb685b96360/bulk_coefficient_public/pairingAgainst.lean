module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkSuperPoly
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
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



variable {R : Type} [CommRing R] (V : ℕ → Type) [∀ j, AddCommGroup (V j)]
  [∀ j, Module R (V j)] (d : PNat → ℕ)





variable {V} {U : ℕ → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module R (U j)]

/-- The pairing of a class `e` with elements of `E ⊗ R[b]`, whose coefficients stand on the
right: `v ⊗ s` goes to `B(e, v) ⊗ s`. Here `R[b]` is `ConeBulkSuperPoly R d`, the bulk
superpolynomial algebra determined by `d`: the generator `b_a` has degree `d a` and parity
`d a` mod 2, even generators are polynomial variables, odd generators are exterior
(anticommuting, square-zero), and homogeneous generators supercommute. The map is the
scalar extension (right tensoring with `R[b]`) of `B e`, hence no sign from the
coefficients. Stated over a general commutative ring `R`; the complex case is `R = ℂ`. -/
@[blueprint "bulk_pairing_against"]
def pairingAgainst (B : (⨁ j, V j) →ₗ[R] (⨁ j, V j) →ₗ[R] (⨁ j, U j)) (e : ⨁ j, V j) :
    ((⨁ j, V j) ⊗[R] ConeBulkSuperPoly R d) →ₗ[R] ((⨁ j, U j) ⊗[R] ConeBulkSuperPoly R d) :=
  LinearMap.rTensor (ConeBulkSuperPoly R d) (B e)



end HodgeAtoms.FormalLoop

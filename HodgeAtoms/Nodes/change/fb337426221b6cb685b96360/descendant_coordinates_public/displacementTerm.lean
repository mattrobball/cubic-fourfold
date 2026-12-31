module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkBasis
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.coordinateIndex
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.weight
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)






/-- The `a`th term `t_a φ_a z^(k_a) = (-1)^(deg φ_a) φ_a t_a z^(k_a)` of the universal displacement,
written with its coefficient on the right. -/
def displacementTerm (a : {a : ℕ // 0 < a}) :
    LoopPolynomials ((⨁ j, V j) ⊗[ℂ] ConeBulkSuperPoly ℂ co.weight) M ℤ :=
  Finsupp.single 0 (Finsupp.single (co.power a : ℤ)
    (DirectSum.lof ℂ ℕ V (co.deg a) ((-1 : ℂ) ^ co.deg a • co.cls a) ⊗ₜ
      bulkBasis co.weight (coordinateIndex co.weight a)))





end HodgeAtoms.FormalLoop

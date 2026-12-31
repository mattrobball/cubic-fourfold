module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open BlowupCoefficientRings NativeFilteredGradedModuleCompletion

section Tensor

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {A : Type} [AddCommGroup A] [Module ℂ A] (p : ℤ → Submodule ℂ A)

/-- The total degree of a pure tensor of homogeneous elements. -/
theorem lof_tmul_mem_gradedTensorDegreePiece (n : ℕ) (w : ℤ) (a : V n) (q : A)
    (hq : q ∈ p (w - n)) :
    DirectSum.lof ℂ ℕ V n a ⊗ₜ[ℂ] q ∈ gradedTensorDegreePiece (V := V) p w :=
  Submodule.mem_iSup_of_mem n ⟨a ⊗ₜ ⟨q, hq⟩, TensorProduct.map_tmul _ _ _ _⟩




end Tensor

section Bilinear














end Bilinear

end HodgeAtoms.EquivariantLoop

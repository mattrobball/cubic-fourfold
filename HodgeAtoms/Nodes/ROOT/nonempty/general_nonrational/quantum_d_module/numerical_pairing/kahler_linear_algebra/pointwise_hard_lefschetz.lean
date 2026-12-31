module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_commutator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.graded_sl2_hard_lefschetz
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.graded_raise_iterate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_operator
import Mathlib.CategoryTheory.Countable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open TauCeti
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Pointwise hard Lefschetz.** For an orthogonal complex structure on a real inner product
space of dimension `2 n`, the `k`-th power of the Lefschetz operator is a bijection from forms of
degree `n - k` to forms of degree `n + k` (with values in a finite-dimensional real space). -/
@[blueprint "pointwise_hard_lefschetz"]
theorem pointwiseHardLefschetz (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n)
    (k : ℕ) (hk : k ≤ n) :
    Function.Bijective (gradedRaiseIterate (M := fun p => V [⋀^Fin p]→L[ℝ] F)
      (fun p => kahlerLefschetzOperator J p) k (n - k)) := by
  classical
  haveI : ∀ p, FiniteDimensional ℝ (V [⋀^Fin p]→L[ℝ] F) := fun p =>
    finiteDimensionalContinuousAlternatingMap ℝ V F (Fin p)
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨h0, h1, h2⟩ := kahlerLefschetz_commutator (F := F) J hJ hn b
  exact gradedSl2_hardLefschetz (M := fun p => V [⋀^Fin p]→L[ℝ] F) n
    (fun p => kahlerLefschetzOperator J p) (fun p => kahlerDualLefschetz J b p)
    (fun p hp x => ContinuousAlternatingMap.eq_zero_of_finrank_lt x (by simpa [hn] using hp))
    h0 h1 h2 k hk

end HodgeAtoms

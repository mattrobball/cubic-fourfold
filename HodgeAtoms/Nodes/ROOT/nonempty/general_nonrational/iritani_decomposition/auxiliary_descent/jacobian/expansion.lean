module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.ramified_entry
public import Mathlib.LinearAlgebra.Matrix.Basis

public section

namespace HodgeAtoms
open BlowupCoefficientRings

/-- A coefficientwise comparison of expansions is a constant change of
rows of the matrix over the Laurent completion. -/
theorem iritaniJacobianBlockExpansion {d : ℤ}
    {S : Type} [CommRing S] [Algebra ℂ S] {G : ℤ → Submodule ℂ S}
    (p : LaurentCompletionPresentation ℂ 2 d S G)
    {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis I ℂ V) (U : Module.Basis J ℂ V) (x : I → S) (y : J → S)
    (h : ∀ m n, (∑ i, p.coefficient m n (x i) • B i) =
      ∑ j, p.coefficient m n (y j) • U j) (l : I) :
    x l = ∑ j, B.toMatrix U l j • y j := by
  classical
  apply sub_eq_zero.mp
  apply p.eq_zero_of_coefficient
  intro m n
  rw [map_sub, sub_eq_zero, map_sum]
  have he := congrArg (B.coord l) (h m n)
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at he
  · simpa [map_smul, Module.Basis.coord_apply, Module.Basis.toMatrix_apply,
      smul_eq_mul, mul_comm] using he
  · intro i _ hi
    simp [Module.Basis.coord_apply, hi]

end HodgeAtoms

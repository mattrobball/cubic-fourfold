module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.graph_coordinates
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic

public section

open CategoryTheory

namespace HodgeAtoms

/-- The coordinates of the lift of a symmetric-algebra element in the monomial coordinates of
the target symmetric power are the evaluation of its coordinates: the polynomial formed from
the coordinates of the lift of each dual basis vector, substituted into the polynomial
coefficients of the element. This is the statement that substitution computes restrictions of
symmetric tensors, with no homogeneity assumption on `F`. -/
@[blueprint "symmetric_algebra_lift_coordinates"]
theorem symmetric_algebra_lift_coordinates
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (w : Module.Basis (Fin 2) ℂ W)
    (L : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ W)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V)) :
    SymmetricAlgebra.equivMvPolynomial w.dualBasis
        (SymmetricAlgebra.lift (R := ℂ) ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ W)) ∘ₗ L) F) =
      MvPolynomial.aeval
        (fun k => SymmetricAlgebra.equivMvPolynomial w.dualBasis
          (SymmetricAlgebra.ι ℂ (Module.Dual ℂ W) (L (b.dualBasis k))))
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis F) := by
  classical
  set v := fun k => SymmetricAlgebra.equivMvPolynomial w.dualBasis
    (SymmetricAlgebra.ι ℂ (Module.Dual ℂ W) (L (b.dualBasis k))) with hv
  have key :
      (SymmetricAlgebra.equivMvPolynomial w.dualBasis).toAlgHom.comp
          (SymmetricAlgebra.lift (R := ℂ) ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ W)) ∘ₗ L)) =
        (MvPolynomial.aeval v).comp
          (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply b.dualBasis.ext
    intro k
    show SymmetricAlgebra.equivMvPolynomial w.dualBasis
        (SymmetricAlgebra.lift (R := ℂ) ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ W)) ∘ₗ L)
          ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) (b.dualBasis k))) =
      MvPolynomial.aeval v ((SymmetricAlgebra.equivMvPolynomial b.dualBasis)
        ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) (b.dualBasis k)))
    have hlhs : SymmetricAlgebra.equivMvPolynomial w.dualBasis
          (SymmetricAlgebra.lift (R := ℂ) ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ W)) ∘ₗ L)
            ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) (b.dualBasis k))) =
        SymmetricAlgebra.equivMvPolynomial w.dualBasis
          (SymmetricAlgebra.ι ℂ (Module.Dual ℂ W) (L (b.dualBasis k))) := by
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    have hrhs : MvPolynomial.aeval v ((SymmetricAlgebra.equivMvPolynomial b.dualBasis)
          ((SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) (b.dualBasis k))) = v k := by
      rw [SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis,
        MvPolynomial.aeval_X]
    rw [hlhs, hrhs]
  exact congrFun (congrArg DFunLike.coe key) F

end HodgeAtoms

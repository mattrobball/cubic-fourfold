module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms

/-- On the total rational singular cohomology of a smooth connected projective complex variety,
every rational multilinear form whose complexification is invariant under the complexified
Hodge-circle action is invariant under the complex points of the smallest rational algebraic
subgroup containing that circle. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form"]
theorem hodgeInvariantRationalForm
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) :
    let H := DirectSum ℕ (fun k : ℕ =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
          (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))))
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
    ∀ (D : RationalHodgeStructure H)
      (n : ℕ) (hn : 1 ≤ n)
      (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ),
    let F_C := formStabilizerScalarExtension F ℂ
    (∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
      F_C (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (v i)) = F_C v) →
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
      (v : Fin n → ℂ ⊗[ℚ] H),
      F_C (fun i => hodgeGroupComplexPointActionHom H D p (v i)) = F_C v := by
  intro H D n _ F F_C hCircle p v
  letI : FiniteDimensional ℚ H :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
  exact rationalFormHodgeInvariant H D n F hCircle p v

end HodgeAtoms

end

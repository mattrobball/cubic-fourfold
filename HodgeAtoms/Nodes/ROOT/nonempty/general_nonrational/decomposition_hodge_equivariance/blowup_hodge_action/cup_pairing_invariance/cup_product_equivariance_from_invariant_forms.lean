module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.ModelTheory.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open CategoryTheory AlgebraicGeometry Algebra
open scoped TensorProduct

namespace HodgeAtoms

/-- On the total rational singular cohomology of a smooth projective complex variety, the native
complex-point Hodge-group action preserves a product whenever its associated nondegenerate
bilinear and trilinear forms are invariant. For the variety's singular cup product, these forms
are the Poincare pairing and its associated triple pairing from the node statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_product_equivariance_from_invariant_forms"]
theorem cup_product_equivariance_from_invariant_forms
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) :
    let H := DirectSum ℕ (fun k : ℕ =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
          (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))))
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
    ∀ (D : RationalHodgeStructure H),
      let ρ := hodgeGroupComplexPointActionHom H D
      let V := ℂ ⊗[ℚ] H
      ∀ (cup : V →ₗ[ℂ] V →ₗ[ℂ] V) (B : LinearMap.BilinForm ℂ V)
        (T : V → V → V → ℂ),
        (∀ x y z, B (cup x y) z = T x y z) →
        (∀ x, (∀ y, B x y = 0) → x = 0) →
        (∀ g x y, B (ρ g x) (ρ g y) = B x y) →
        (∀ g x y z, T (ρ g x) (ρ g y) (ρ g z) = T x y z) →
        ∀ g x y, ρ g (cup x y) = cup (ρ g x) (ρ g y) := by
  intro H D ρ V cup B T hPair hNondeg hB hT g x y
  apply sub_eq_zero.mp
  apply hNondeg
  intro w
  let v : V := (ρ g).symm w
  have hw : ρ g v = w := (ρ g).apply_symm_apply w
  have h : B (ρ g (cup x y)) w = B (cup (ρ g x) (ρ g y)) w := by
    rw [← hw, hB, hPair, hPair, hT]
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

end HodgeAtoms

end

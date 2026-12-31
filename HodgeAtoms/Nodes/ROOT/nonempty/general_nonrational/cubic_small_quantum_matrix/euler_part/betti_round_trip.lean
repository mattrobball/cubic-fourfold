module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- A direct sum of linear equivalences acts on a homogeneous element in its own component. -/
theorem congrLinearEquiv_of {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} {N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (F : ∀ i, M i ≃ₗ[R] N i) (i : ι) (x : M i) :
    DirectSum.congrLinearEquiv F (DirectSum.of M i x) = DirectSum.of N i (F i x) := by
  rw [DirectSum.coe_congrLinearEquiv]
  exact DirectSum.lmap_of _ _ _

/-- Carrying a class from coefficients `ULift ℂ` to HodgeConjecture's complex cohomology and then
to Tau Ceti's complex cohomology is the direct coefficient comparison. -/
theorem complexBettiToTauCeti_complexPointULiftToBetti
    (X : Over (Spec (CommRingCat.of ℂ))) [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (w : ⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of (ComplexPoint X))))) :
    complexBettiToTauCeti (TopCat.of (ComplexPoint X)) (complexPointULiftToBetti X w) =
      DirectSum.congrLinearEquiv
        (fun r => (actualComplexPointSingularCohomologyULiftIso X ℂ r).toLinearEquiv) w := by
  induction w using DirectSum.induction_on with
  | zero => (simp only [map_zero]) <;> rfl
  | of r x =>
    unfold complexBettiToTauCeti complexPointULiftToBetti
    rw [congrLinearEquiv_of, congrLinearEquiv_of, congrLinearEquiv_of]
    exact congrArg (DirectSum.of _ r) (LinearEquiv.symm_apply_apply
      (complexBettiCompare (TopCat.of (ComplexPoint X)) r)
      ((actualComplexPointSingularCohomologyULiftIso X ℂ r).toLinearEquiv x))
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    rfl

end HodgeAtoms

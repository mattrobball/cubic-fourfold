module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace HodgeAtoms

/-- The linear equivalence matching two bases of one-dimensional fibres is continuous in
both directions when each fibre is continuously linearly trivialized over the complex line. -/
@[blueprint "fiber_equivalences_from_compatible_frames_basis_transport"]
theorem fiberEquivalencesFromCompatibleFrames_basisTransport
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    [TopologicalSpace A] [TopologicalSpace B]
    (bA : Module.Basis Unit ℂ A) (bB : Module.Basis Unit ℂ B)
    (eA : A ≃L[ℂ] ℂ) (eB : B ≃L[ℂ] ℂ) :
    ∃ e : A ≃L[ℂ] B, e.toLinearEquiv = bA.equiv bB (Equiv.refl Unit) := by
  let l := bA.equiv bB (Equiv.refl Unit)
  let model := (eA.symm.toLinearEquiv.trans l).trans eB.toLinearEquiv
  refine ⟨(eA.trans model.toContinuousLinearEquiv).trans eB.symm, ?_⟩
  ext x
  simp [model, l]

end HodgeAtoms

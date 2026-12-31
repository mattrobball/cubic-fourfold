module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import Mathlib.LinearAlgebra.Quotient.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine
import Mathlib.LinearAlgebra.Isomorphisms

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On an affine scheme, under any linear coordinates on the global sections of a
quasi-coherent module, killing a section amounts to quotienting by its span. -/
theorem affineCokernelSections {X : Scheme.{u}} [IsAffine X] {M : X.Modules}
    [M.IsQuasicoherent] (f : Scheme.Modules.unit X ⟶ M)
    {N : Type u} [AddCommGroup N] [Module Γ(X, ⊤) N] (e : Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] N) :
    ∃ c : (N ⧸ Submodule.span Γ(X, ⊤) {e (f.app ⊤ (1 : Γ(X, ⊤)))}) ≃ₗ[Γ(X, ⊤)]
        Γ(cokernel (C := X.Modules) f, ⊤),
      ∀ x : Γ(M, ⊤), c (Submodule.Quotient.mk (e x)) =
        (cokernel.π (C := X.Modules) f).app ⊤ x := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let π := cokernel.π (C := X.Modules) f
  let p : N →ₗ[Γ(X, ⊤)] Γ(cokernel (C := X.Modules) f, ⊤) :=
    (π.val.app (Opposite.op ⊤)).hom.comp e.symm.toLinearMap
  have hp : Function.Surjective p :=
    (Stacks.Algebraization.surjective_app_of_epi_of_isAffineOpen π U).comp e.symm.surjective
  have h₁ (r : Γ(X, ⊤)) : f.app ⊤ r = r • f.app ⊤ (1 : Γ(X, ⊤)) := by
    have h := (f.val.app (Opposite.op ⊤)).hom.map_smul r (1 : Γ(X, ⊤))
    exact (congrArg (fun z : Γ(X, ⊤) => f.app ⊤ z) (mul_one r).symm).trans h
  have hk : LinearMap.ker p = Submodule.span Γ(X, ⊤) {e (f.app ⊤ (1 : Γ(X, ⊤)))} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine (Stacks.Algebraization.affine_sections_cokernel_exact f U (e.symm x)).trans ?_
    constructor
    · rintro ⟨r, hr⟩
      let t : Γ(X, ⊤) := r
      refine ⟨t, ?_⟩
      exact (e.map_smul t _).symm.trans
        ((congrArg e ((h₁ t).symm.trans hr)).trans (e.apply_symm_apply x))
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [← map_smul, e.symm_apply_apply]
      exact h₁ r
  refine ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (p.quotKerEquivOfSurjective hp), ?_⟩
  intro x
  change π.app ⊤ (e.symm (e x)) = _
  rw [e.symm_apply_apply]

end HodgeAtoms.Stack

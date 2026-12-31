module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public section

namespace HodgeAtoms.Stack

/-- Linear maps out of a quotient of a finitely supported function space are determined by their
values on the images of the singleton generators. -/
@[blueprint "rational_chow_finsupp_ext"]
theorem rationalChowFinsupp_ext
    {ι : Type*} (R : Submodule ℚ (ι →₀ ℚ))
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : ((ι →₀ ℚ) ⧸ R) ≃ₗ[ℚ] V)
    {A B : V →ₗ[ℚ] W}
    (h : ∀ i,
      A (e (Submodule.Quotient.mk (Finsupp.single i (1 : ℚ)))) =
        B (e (Submodule.Quotient.mk (Finsupp.single i (1 : ℚ))))) :
    A = B := by
  have hsingle : ∀ i c,
      A (e (Submodule.Quotient.mk (Finsupp.single i c))) =
        B (e (Submodule.Quotient.mk (Finsupp.single i c))) := by
    intro i c
    change A (e (Submodule.mkQ R (Finsupp.single i c))) =
      B (e (Submodule.mkQ R (Finsupp.single i c)))
    have h1 : A (e (Submodule.mkQ R (Finsupp.single i (1 : ℚ)))) =
        B (e (Submodule.mkQ R (Finsupp.single i (1 : ℚ)))) := h i
    have hs : Finsupp.single i c = c • Finsupp.single i (1 : ℚ) := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    calc
      A (e (Submodule.mkQ R (Finsupp.single i c))) =
          c • A (e (Submodule.mkQ R (Finsupp.single i (1 : ℚ)))) := by
        rw [hs]
        simp only [map_smul]
      _ = c • B (e (Submodule.mkQ R (Finsupp.single i (1 : ℚ)))) := by
        rw [h1]
      _ = B (e (Submodule.mkQ R (Finsupp.single i c))) := by
        rw [hs]
        simp only [map_smul]
  have hcomp :
      A.comp (e.toLinearMap.comp (Submodule.mkQ R)) =
        B.comp (e.toLinearMap.comp (Submodule.mkQ R)) := by
    apply Finsupp.lhom_ext
    intro i c
    exact hsingle i c
  have hA : A.comp e.toLinearMap = B.comp e.toLinearMap := by
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective R q
    exact LinearMap.congr_fun hcomp f
  apply LinearMap.ext
  intro x
  obtain ⟨q, rfl⟩ := e.surjective x
  exact LinearMap.congr_fun hA q

end HodgeAtoms.Stack

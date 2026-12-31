module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finsupp.SMul
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.loopDegreePiece

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

variable {𝕜 : Type} [CommRing 𝕜] {C : Type} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) {M : Type} [AddCommMonoid M] (degM : M →+ ℤ)
  {ι : Type} (degι : ι → ℤ)



/-- A monomial with homogeneous coefficient is homogeneous. -/
theorem single_mem_loopDegreePiece (w : ℤ) (m : M) (i : ι) (x : C)
    (hx : x ∈ G (w - degM m - degι i)) :
    (Finsupp.single m (Finsupp.single i x) : LoopPolynomials C M ι) ∈
      loopDegreePiece G degM degι w := by
  classical
  rw [mem_loopDegreePiece_iff]
  intro m' i'
  by_cases hm : m = m'
  · subst hm
    rw [Finsupp.single_eq_same]
    by_cases hi : i = i'
    · subst hi
      rw [Finsupp.single_eq_same]
      exact hx
    · rw [Finsupp.single_eq_of_ne' hi]
      exact Submodule.zero_mem _
  · rw [Finsupp.single_eq_of_ne' hm]
    exact Submodule.zero_mem _

end HodgeAtoms.FormalLoop

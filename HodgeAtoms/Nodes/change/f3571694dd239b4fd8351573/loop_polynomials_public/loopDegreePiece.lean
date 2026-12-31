module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

universe u

variable {𝕜 : Type u} [CommRing 𝕜] {C : Type u} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) {M : Type u} [AddCommMonoid M] (degM : M →+ ℤ)
  {ι : Type u} (degι : ι → ℤ)


/-- The total-degree-`w` part: the coefficient of `Q^m x_i` is homogeneous of degree
`w - deg Q^m - deg x_i`. -/
def loopDegreePiece (w : ℤ) : Submodule 𝕜 (LoopPolynomials C M ι) :=
  Finsupp.submodule fun m => Finsupp.submodule fun i => G (w - degM m - degι i)

/-- Membership in the total-degree-`w` part, coefficient by coefficient. -/
theorem mem_loopDegreePiece_iff (w : ℤ) (f : LoopPolynomials C M ι) :
    f ∈ loopDegreePiece G degM degι w ↔
      ∀ m i, f m i ∈ G (w - degM m - degι i) := by
  simp [loopDegreePiece, Finsupp.mem_submodule_iff]

end HodgeAtoms.FormalLoop

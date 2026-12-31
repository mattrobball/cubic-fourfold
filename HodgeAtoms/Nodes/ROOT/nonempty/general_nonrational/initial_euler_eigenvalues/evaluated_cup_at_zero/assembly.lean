module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Complex.Basic

public section

namespace HodgeAtoms

/-- If `t` is a finite sum of products `f i * g i` and right multiplication by each `g i`
multiplies the value of the algebra homomorphism `ρ` by `c i`, then `ρ t = ∑ i, ρ (f i) * c i`. -/
theorem evaluatedCupAtZero_assembly
    {A S ι : Type*} [Ring A] [Algebra ℂ A] [CommRing S] [Algebra ℂ S] [Fintype ι]
    (ρ : A →ₐ[ℂ] S) {t : A} {f g : ι → A} {c : ι → S}
    (h1 : t = ∑ i, f i * g i)
    (h2 : ∀ (i : ι) (x : A), ρ (x * g i) = ρ x * c i) :
    ρ t = ∑ i, ρ (f i) * c i := by
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun i _ => h2 i (f i)

end HodgeAtoms

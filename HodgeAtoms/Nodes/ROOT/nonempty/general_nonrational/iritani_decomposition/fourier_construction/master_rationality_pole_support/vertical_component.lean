module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

public section

namespace HodgeAtoms

/-- A vertical component of degrees p and p+q at the two ends can pay for
both fibre shifts at once. Setting either bound to zero gives the single-end
effectivity assertion. -/
theorem master_contact_effective_of_vertical_component {A : Type*} [AddCommMonoid A]
    (Q : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hx : (0, ![1, -1, 0]) ∈ Q) (hy : (0, ![0, 1, 0]) ∈ Q)
    (δ : A × (Fin 3 → ℤ)) (p q : ℤ) (e : Q)
    (he : δ = (0, ![p, q, 0]) + e.val)
    (a b : ℕ) (ha : (a : ℤ) ≤ p) (hb : (b : ℤ) ≤ p + q) :
    ∃ d : Q, δ = (0, ![(a : ℤ), (b : ℤ) - a, 0]) + d.val := by
  let x : A × (Fin 3 → ℤ) := (0, ![1, -1, 0])
  let y : A × (Fin 3 → ℤ) := (0, ![0, 1, 0])
  let u := (p - a).toNat
  let v := (p + q - b).toNat
  have h : ((0, ![p, q, 0]) : A × (Fin 3 → ℤ)) =
      (0, ![(a : ℤ), (b : ℤ) - a, 0]) + (u • x + v • y) := by
    refine Prod.ext (by simp [x, y]) (funext fun i => ?_)
    fin_cases i <;> simp [x, y, u, v] <;> omega
  refine ⟨⟨u • x + v • y + e.val,
    Q.add_mem (Q.add_mem (Q.nsmul_mem hx u) (Q.nsmul_mem hy v)) e.property⟩, ?_⟩
  rw [he, h, add_assoc]

end HodgeAtoms

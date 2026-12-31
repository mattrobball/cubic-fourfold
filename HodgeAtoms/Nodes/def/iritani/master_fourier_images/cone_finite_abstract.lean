module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Abstract finiteness below a cone: if an additive real functional is
nonnegative on a submonoid `C` of an additive commutative group and has finite
strict sublevel sets along `coord`, then for every `l` only finitely many
indices `d` satisfy `l - coord d ∈ C`. -/
theorem finite_sub_mem_cone_of_energy {Λ D : Type*} [AddCommGroup Λ]
    {coord : D → Λ} {Φ : Λ →+ ℝ} {C : AddSubmonoid Λ}
    (hΦC : ∀ c ∈ C, 0 ≤ Φ c)
    (hfin : ∀ B : ℝ, {d : D | Φ (coord d) < B}.Finite) (l : Λ) :
    {d : D | l - coord d ∈ C}.Finite := by
  refine Set.Finite.subset (hfin (Φ l + 1)) fun d hd => ?_
  have hnonneg : 0 ≤ Φ (l - coord d) := hΦC _ hd
  rw [map_sub] at hnonneg
  have : Φ (coord d) ≤ Φ l := by linarith
  exact lt_of_le_of_lt this (lt_add_one _)

/-- Abstract finiteness of an antidiagonal: if a nonnegative additive energy
on the ambient group restricts to finite sublevel sets on `D` along an additive
`coord`, then for every `d` only finitely many pairs sum to `d`. -/
theorem finite_antidiagonal_of_energy {Λ D : Type*} [AddCommGroup Λ] [AddCommMonoid D]
    {coord : D → Λ} {Φ : Λ →+ ℝ} (hcancel : ∀ {a b c : D}, a + b = a + c → b = c)
    (hcoord : ∀ a b : D, coord (a + b) = coord a + coord b)
    (hΦnn : ∀ d : D, 0 ≤ Φ (coord d))
    (hfin : ∀ B : ℝ, {d : D | Φ (coord d) < B}.Finite) (d : D) :
    {p : D × D | p.1 + p.2 = d}.Finite := by
  refine Set.Finite.of_injOn (f := Prod.fst)
    (t := {e : D | Φ (coord e) < Φ (coord d) + 1}) ?_ ?_ (hfin _)
  · intro p hp
    have hp' : p.1 + p.2 = d := hp
    have h1 : Φ (coord p.1) ≤ Φ (coord d) := by
      have hsum : Φ (coord p.1) + Φ (coord p.2) = Φ (coord d) := by
        rw [← map_add, ← hcoord, hp']
      have h2 := hΦnn p.2
      linarith
    exact lt_of_le_of_lt h1 (lt_add_one _)
  · intro p hp q hq hpq
    have hp' : p.1 + p.2 = d := hp
    have hq' : q.1 + q.2 = d := hq
    apply Prod.ext hpq
    exact hcancel (hp'.trans (hq'.symm.trans (congrArg (· + q.2) hpq.symm)))

end HodgeAtoms

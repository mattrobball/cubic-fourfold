module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Div

public section

open Polynomial

namespace HodgeAtoms

/-- The polynomial step in the chamber kernel calculation. The equation for the kernel
of restriction is supplied separately by the blowup coordinates. -/
@[blueprint "kirwan_polynomial_kernel"]
theorem kirwanPolynomialKernel {A : Type*} [Ring A] {V B C : Type*}
    [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]
    (D : A) (hD : ∀ a : A, Commute a D)
    (restrict : V →+ Polynomial A)
    (special : Polynomial A →+ V) (infinity : B →+ V) (center : C →+ V)
    (hSpecial : ∀ q, restrict (special q) = (Polynomial.X - Polynomial.C D) * q)
    (hInfinity : ∀ b, restrict (infinity b) = 0)
    (hCenter : ∀ c, restrict (center c) = 0)
    (hResidual : ∀ v, restrict v = 0 → ∃ b c, v = infinity b + center c) (v : V) :
    let ev := Polynomial.eval₂RingHom' (RingHom.id A) D hD
    ev (restrict v) = 0 ↔ ∃ q b c, v = special q + infinity b + center c := by
  let ev := Polynomial.eval₂RingHom' (RingHom.id A) D hD
  let p := Polynomial.X - Polynomial.C D
  have hp : ev p = 0 := by
    change Polynomial.eval₂ (RingHom.id A) D (Polynomial.X - Polynomial.C D) = 0
    simp
  change ev (restrict v) = 0 ↔ _
  constructor
  · intro hv
    have hm := (restrict v).modByMonic_add_div p
    have hrem : (restrict v) %ₘ p = 0 := by
      nontriviality A
      have hdegree : ((restrict v) %ₘ p).degree < 1 := by
        simpa only [p, Polynomial.degree_X_sub_C] using
          Polynomial.degree_modByMonic_lt (restrict v) (Polynomial.monic_X_sub_C D)
      have hle : ((restrict v) %ₘ p).degree ≤ 0 := by
        cases hcase : (restrict v %ₘ p).degree with
        | bot => exact bot_le
        | coe n =>
          rw [hcase] at hdegree
          exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdegree))
      have he : ev (restrict v %ₘ p) = 0 := by
        have h := congrArg ev hm
        simpa only [map_add, map_mul, hp, zero_mul, add_zero, hv] using h
      have hconst := Polynomial.eq_C_of_degree_le_zero hle
      have hcoeff : (restrict v %ₘ p).coeff 0 = 0 := by
        rw [hconst] at he
        simpa [ev] using he
      rw [hconst, hcoeff, map_zero]
    let q := restrict v /ₘ p
    have hq : restrict v = p * q := by simpa only [hrem, zero_add] using hm.symm
    have hz : restrict (v - special q) = 0 := by
      rw [map_sub, hq, hSpecial, sub_self]
    obtain ⟨b, c, hbc⟩ := hResidual _ hz
    refine ⟨q, b, c, ?_⟩
    calc
      v = infinity b + center c + special q := sub_eq_iff_eq_add.mp hbc
      _ = special q + infinity b + center c := by rw [add_right_comm, add_comm (infinity b)]
  · rintro ⟨q, b, c, rfl⟩
    simp only [map_add, hSpecial, hInfinity, hCenter, map_zero, add_zero]
    change ev (p * q) = 0
    rw [map_mul, hp, zero_mul]

end HodgeAtoms

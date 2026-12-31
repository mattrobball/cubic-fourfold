module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments

public section
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

/-- Integer exponents in the cap continuation: the scalar character unit
commutes with the normalized unit, so its powers separate. -/
theorem bigJFixed_cap_continuation_int {R : Type*} {V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    (c : R →+* Laur) (t : Rˣ) (ψ : (Module.End R V)ˣ) (P : V →+ Laur)
    (hP : ∀ a x, P (a • x) = c a * P x) (z : V) (e : ℤ) :
    P ((↑(ψ ^ e) : Module.End R V) z) =
      c (↑(t ^ e) : R) * P ((↑((Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ) ^ e) :
        Module.End R V) z) := by
  let u : (Module.End R V)ˣ :=
    Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ
  have hu_eq : u = Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ := rfl
  have hψ : ψ = Units.map (algebraMap R (Module.End R V)).toMonoidHom t * u := by
    rw [hu_eq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hcomm : Commute (Units.map (algebraMap R (Module.End R V)).toMonoidHom t) u := by
    have hval : (Units.map (algebraMap R (Module.End R V)).toMonoidHom t) *
        (u : Module.End R V) = (u : Module.End R V) *
          (Units.map (algebraMap R (Module.End R V)).toMonoidHom t) := by
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      exact Algebra.commutes (t : R) (u : Module.End R V)
    exact Units.ext hval
  have hval : (↑(ψ ^ e) : Module.End R V) =
      algebraMap R (Module.End R V) (↑(t ^ e) : R) * (↑(u ^ e) : Module.End R V) := by
    rw [hψ, hcomm.mul_zpow, Units.val_mul]
    congr 1
    simp only [← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← hu_eq]
  rw [hval, Module.End.mul_apply, Module.algebraMap_end_apply, hP]

/-- A component defined by integer powers of a normalized cap unit, multiplied
by the corresponding Laurent power, satisfies a finite backwards recurrence. -/
theorem bigJFixed_inverse_recurrence {R : Type*} {V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    (c : R →+* Laur) (t : Rˣ) (w : ℂˣ)
    (ht : c (t : R) = (w : ℂ) • LaurentPolynomial.T 1)
    (ψ : (Module.End R V)ˣ)
    (hu : IsNilpotent (1 - ((Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ) :
      Module.End R V)))
    (P : V →+ Laur) (hP : ∀ a x, P (a • x) = c a * P x) (z : V) :
    ∃ (s : Finset ℕ) (coeff : ℕ → ℂ), ∀ l : ℤ,
      P ((↑(ψ ^ (-l - 1)) : Module.End R V) z) * LaurentPolynomial.T l =
        ∑ j ∈ s, coeff j • (P ((↑(ψ ^ (-(l - ((j : ℤ) + 1)) - 1)) : Module.End R V) z) *
          LaurentPolynomial.T (l - ((j : ℤ) + 1))) := by
  let u : (Module.End R V)ˣ :=
    Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ
  have hu_eq : u = Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ := rfl
  let Q : Module.End R V →+ Laur := {
    toFun := fun f => P (f z) * LaurentPolynomial.T (-1)
    map_zero' := by simp
    map_add' := by intro f g; simp [add_mul] }
  have hQapply : ∀ f : Module.End R V, Q f = P (f z) * LaurentPolynomial.T (-1) :=
    fun f => rfl
  have hct : ∀ e : ℤ, c (↑(t ^ e) : R) = (↑(w ^ e) : ℂ) • LaurentPolynomial.T e := by
    intro e
    let τ : Laurˣ := Units.map c.toMonoidHom t
    let W : Laurˣ := Units.map (algebraMap ℂ Laur).toMonoidHom w
    let U1 : Laurˣ := (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
    have hU1 : (U1 : Laur) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
    have hτ : τ = W * U1 := by
      apply Units.ext
      simp only [τ, W, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        Units.val_mul]
      rw [hU1, Algebra.smul_def] at *
      exact ht
    have hcomm : Commute W U1 := by
      have hval : W * U1 = U1 * W := by
        apply Units.ext
        simp only [Units.val_mul, hU1, W, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_coe]
        exact mul_comm _ _
      exact hval
    have hUe : ∀ e : ℤ, (↑(U1 ^ e) : Laur) = LaurentPolynomial.T e := by
      intro e
      have hUinv : U1⁻¹ = (LaurentPolynomial.isUnit_T (R := ℂ) (-1)).unit := by
        have hprod : (LaurentPolynomial.isUnit_T (R := ℂ) (-1)).unit * U1 = 1 := by
          apply Units.ext
          simp only [U1, Units.val_mul, IsUnit.unit_spec, Units.val_one]
          rw [← LaurentPolynomial.T_add]
          simp
        exact inv_eq_of_mul_eq_one_left hprod
      rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
      · rw [zpow_natCast, Units.val_pow_eq_pow_val, hU1, LaurentPolynomial.T_pow]
        simp
      · have he : U1 ^ (-(n : ℤ)) = (U1⁻¹) ^ n := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        rw [he, hUinv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow]
        congr 1
        push_cast
        ring
    calc c (↑(t ^ e) : R) = (↑(τ ^ e) : Laur) := by
          simp only [τ, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
            MonoidHom.coe_coe]
      _ = (↑(W ^ e) : Laur) * (↑(U1 ^ e) : Laur) := by
          rw [hτ, hcomm.mul_zpow, Units.val_mul]
      _ = algebraMap ℂ Laur (↑(w ^ e) : ℂ) * LaurentPolynomial.T e := by
          rw [hUe e]
          congr 1
          simp only [W, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
            MonoidHom.coe_coe]
      _ = (↑(w ^ e) : ℂ) • LaurentPolynomial.T e := (Algebra.smul_def _ _).symm
  obtain ⟨s, coeff, h⟩ := bigJFixed_chow_moments u hu w Q
  have hg : ∀ k : ℤ, (↑(w ^ (-k - 1)) : ℂ) • Q ((↑(u ^ (-k - 1)) : Module.End R V)) =
      P ((↑(ψ ^ (-k - 1)) : Module.End R V) z) * LaurentPolynomial.T k := by
    intro k
    rw [hQapply, bigJFixed_cap_continuation_int c t ψ P hP z (-k - 1), ← hu_eq, hct]
    rw [Algebra.smul_def, Algebra.smul_def]
    have hT : LaurentPolynomial.T (-k - 1) * LaurentPolynomial.T k =
        (LaurentPolynomial.T (-1) : Laur) := by
      rw [← LaurentPolynomial.T_add, show -k - 1 + k = -1 by omega]
    rw [← hT]
    ring
  refine ⟨s, coeff, fun l => ?_⟩
  refine (hg l).symm.trans ((h l).trans ?_)
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun z => coeff j • z) (hg (l - ((j : ℤ) + 1)))

end HodgeAtoms

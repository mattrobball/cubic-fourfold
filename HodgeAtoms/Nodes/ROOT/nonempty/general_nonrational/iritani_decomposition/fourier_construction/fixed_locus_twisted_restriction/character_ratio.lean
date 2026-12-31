module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.generic_cocharacter_coefficient_vanishing

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

public noncomputable section
open HodgeAtoms.Stack
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

/-- Once the original coordinate has been fixed, every nonzero character
on the covering torus contributes a nonzero numerical multiple of it. -/
theorem bigJFixed_character_ratio
    (c : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (η χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (hη : c (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) η)) = LaurentPolynomial.T 1) :
    ∃ w : ℂˣ, c (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = (w : ℂ) • LaurentPolynomial.T 1 := by
  let j : ULift.{0} (Fin 1) := ⟨0⟩
  let L := (c.comp (algebraMap (EquivariantChowCoefficients.{0} 1) (Localization (equivariantChowDenominators.{0} 1)))).toAddMonoidHom.toRatLinearMap
  let z := L (SymmetricAlgebra.ι ℚ _ (characterLatticeBasis 1 j))
  have gen (x : ULift.{0} (Fin 1) →₀ ℤ) :
      L (equivariantChowCharacterGenerator (r := 1) x) = (x j : ℚ) • z := by
    have he : x = Finsupp.single j (x j) := by
      apply Finsupp.ext; intro i
      rw [Subsingleton.elim i j, Finsupp.single_eq_same]
    conv_lhs => rw [he]
    refine (congrArg L (characterGenerator_eq_sum (Finsupp.single j (x j)))).trans ?_
    rw [Finsupp.sum_single_index (by simp), map_smul]
  have ht : (η j : ℚ) • z = LaurentPolynomial.T 1 := (gen η).symm.trans hη
  have hn : (η j : ℚ) ≠ 0 := by
    intro he
    rw [he, zero_smul] at ht
    exact (LaurentPolynomial.isUnit_T (R := ℂ) 1).ne_zero ht.symm
  have hm : (χ j : ℚ) ≠ 0 := by
    have hu : χ j ≠ 0 := fun he => hχ (Finsupp.ext fun i => by
      rw [Subsingleton.elim i j, he, Finsupp.zero_apply])
    exact_mod_cast hu
  let q : ℚ := χ j / (η j : ℚ)
  have hq : q ≠ 0 := div_ne_zero hm hn
  refine ⟨Units.mk0 (q : ℂ) (by exact_mod_cast hq), (gen χ).trans ?_⟩
  change _ = (q : ℂ) • (LaurentPolynomial.T 1 : Laur)
  rw [← ht, Rat.cast_smul_eq_qsmul ℂ, smul_smul, show q * (η j : ℚ) = (χ j : ℚ) from div_mul_cancel₀ _ hn]

/-- Recover all nonnegative cap powers from the unit normalized by the
character. The resulting formula also makes sense at negative powers. -/
theorem bigJFixed_cap_continuation {R : Type} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (c : R →+* Laur) (t : Rˣ) (w : ℂˣ) (ht : c t = (w : ℂ) • LaurentPolynomial.T 1)
    (ψ : (Module.End R V)ˣ) (P : V →+ Laur) (hP : ∀ a x, P (a • x) = c a * P x)
    (x : V) (n : ℕ) :
    let u := Units.map (algebraMap R (Module.End R V)).toMonoidHom t⁻¹ * ψ
    P (((ψ : Module.End R V) ^ n) x) =
      LaurentPolynomial.T (n : ℤ) * ((↑(w ^ n) : ℂ) • P ((↑(u ^ n) : Module.End R V) x)) := by
  intro u
  have hu : (ψ : Module.End R V) = (t : R) • (u : Module.End R V) := by
    change _ = (t : R) • (algebraMap R (Module.End R V) (↑t⁻¹ : R) * (ψ : Module.End R V))
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hu, smul_pow, LinearMap.smul_apply, hP, map_pow, ht, smul_pow,
    LaurentPolynomial.T_pow, mul_one, smul_mul_assoc, mul_smul_comm, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

end HodgeAtoms

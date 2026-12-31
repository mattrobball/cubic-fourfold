module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_power
public import HodgeAtoms.Nodes.Concepts.localized_equivariant_chow_isogeny_restriction.coefficient_ring
import HodgeAtoms.Nodes.«def».chow.virtual_localization.generic_cocharacter_coefficient_vanishing
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.Basic

public section
open CategoryTheory Opposite TauCeti HodgeAtoms.Stack
namespace HodgeAtoms

local notation "T" => SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ


/-- Evaluate localized coefficients on a stabilizing cover in the original
coordinate, so that the pullback of the standard character maps to T. -/
theorem bigJFixed_laurent_coeff (b : T ⟶ T) (hb : GroupScheme.IsIsogeny b) :
    ∃ (coeff : (Localization (equivariantChowDenominators.{0} 1)) →+* Laur) (χ : ULift.{0} (Fin 1) →₀ ℤ),
      (b ≫ SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
        SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
      coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (equivariantChowCharacterGenerator (r := 1) χ)) =
        LaurentPolynomial.T 1 := by
  classical
  let j : ULift.{0} (Fin 1) := ⟨0⟩
  let a := Finsupp.single j (1 : ℤ)
  let G := SplitTorus.characterGroup (ULift.{0} (Fin 1))
  let H := DiagonalizableGroup.multiplicativeCharacterGroup.{0}
  let ρ := b ≫ SplitTorus.characterGroupSchemeMap (R := ℂ) a
  let hs := DiagonalizableGroup.schemeFunctor_obj ℂ (op G)
  let ht := DiagonalizableGroup.schemeFunctor_obj ℂ (op H)
  let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor ℂ
  let arrow := eqToHom hs ≫ ρ ≫ eqToHom ht.symm
  let f : H ⟶ G := (full.preimage arrow).unop
  have hf : DiagonalizableGroup.groupSchemeMap ℂ f = ρ := by
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom hs)).mp
      ((cancel_mono (eqToHom ht.symm)).mp (by
        simpa only [Category.assoc, arrow, f] using h))
  let m : G := (DiagonalizableGroup.uliftZPowersMulEquiv G).symm (f.hom.hom)
  let χ : ULift.{0} (Fin 1) →₀ ℤ := Multiplicative.toAdd m
  have hχ : ρ = SplitTorus.characterGroupSchemeMap (R := ℂ) χ := by
    refine hf.symm.trans (Eq.trans ?_ ((SplitTorus.characterGroupSchemeMap_def (R := ℂ) χ).trans
      (DiagonalizableGroup.characterGroupSchemeMap_def (R := ℂ) G m)).symm)
    apply congrArg (DiagonalizableGroup.groupSchemeMap ℂ)
    apply FGCommGrpCat.hom_ext
    exact ((DiagonalizableGroup.uliftZPowersMulEquiv G).apply_symm_apply f.hom.hom).symm
  obtain ⟨e, he⟩ := localizedEquivariantChowIsogenyCoefficientRing b hb
  let ev : EquivariantChowCoefficients.{0} 1 →ₐ[ℚ] Laur :=
    SymmetricAlgebra.lift ((characterLatticeBasis 1).constr ℚ fun _ => LaurentPolynomial.T 1)
  have hev : ev (equivariantChowCharacterGenerator (r := 1) a) = LaurentPolynomial.T 1 := by
    refine (congrArg ev (characterGenerator_eq_sum a)).trans ?_
    unfold a
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Int.cast_one, one_smul,
      ev, SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis]
  have hu : ∀ s : equivariantChowDenominators.{0} 1, IsUnit (ev.toRingHom s.val) := by
    intro s
    obtain ⟨n, q, hq, hs⟩ := bigJFixed_character_power s
    change IsUnit (ev s.val)
    rw [hs, map_smul, map_pow, hev, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ Laur)).mul
      ((LaurentPolynomial.isUnit_T 1).pow n)
  let v : (Localization (equivariantChowDenominators.{0} 1)) →+* Laur := IsLocalization.lift hu
  refine ⟨v.comp e.symm.toRingHom, χ, hχ, ?_⟩
  change v (e.symm _) = _
  rw [← he a χ hχ, e.symm_apply_apply]
  exact (IsLocalization.lift_eq hu _).trans hev

end HodgeAtoms

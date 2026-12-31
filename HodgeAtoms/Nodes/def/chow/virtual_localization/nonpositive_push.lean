module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_op_cap_maps_piece
import Mathlib.Algebra.DirectSum.Module

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Surjectivity of the localized proper pushforward from surjectivity of the equivariant
proper pushforward in nonpositive degrees. -/
theorem localizedChow_concentration_surjective_of_nonpos {k : Type u} [Field k] {r : ℕ}
    [NeZero r] (M F : AffineEquivariantDMStack k r)
    (iMap : F.action.action ⟶ M.action.action)
    (hi : IsProperMorphismDMStacks F.isDM M.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        F.stack F.action M.stack M.action iMap))
    (h : ∀ i : ℤ, i ≤ 0 →
      Function.Surjective (equivariantChowPushforward F M iMap hi i)) :
    Function.Surjective (localizedEquivariantChowPushforward F M iMap hi) := by
  classical
  let χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    Additive.ofMul (Multiplicative.ofAdd (Finsupp.single (ULift.up ⟨0, NeZero.pos r⟩) (1 : ℤ)))
  have hχ : χ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  let s : EquivariantChowCoefficients.{u} r := equivariantChowCharacterGenerator χ
  have hs : s ∈ equivariantChowDenominators.{u} r := by
    rw [equivariantChowDenominators_eq]
    exact Submonoid.subset_closure ⟨χ, hχ, rfl⟩
  have hdeg : (equivariantChowCoefficientMap M s).val ∈ EquivariantOperationalChowClass M 1 :=
    equivariantChowCoefficientMap_characterGenerator_mem_class M χ
  obtain ⟨u, hu'⟩ := IsLocalization.map_units
    (S := Localization (equivariantChowDenominators.{u} r)) ⟨s, hs⟩
  have hvs' : (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) *
      algebraMap (EquivariantChowCoefficients.{u} r)
        (Localization (equivariantChowDenominators.{u} r)) s = 1 := by
    rw [← hu']
    exact Units.inv_mul u
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul a x =>
      induction x using DirectSum.induction_on with
      | zero =>
          refine ⟨0, ?_⟩
          exact (map_zero (localizedEquivariantChowPushforward F M iMap hi)).trans
            (LocalizedEquivariantChow.tmul_zero M a).symm
      | of i y =>
          have hmem := equivariantOpCap_of_mem_class_maps_piece_pow M
            (equivariantChowCoefficientMap M s) hdeg y i.toNat
          rw [DirectSum.lof_eq_of] at hmem
          obtain ⟨w, hw⟩ := hmem
          have hd : i - (i.toNat : ℤ) * 1 ≤ 0 := by omega
          obtain ⟨w', hw'⟩ := h (i - (i.toNat : ℤ) * 1) hd w
          refine ⟨LocalizedEquivariantChow.tmul F
            (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat)
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j)
              (i - (i.toNat : ℤ) * 1) w'), ?_⟩
          have ha : a = (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat) *
              algebraMap (EquivariantChowCoefficients.{u} r)
                (Localization (equivariantChowDenominators.{u} r)) (s ^ i.toNat) := by
            rw [map_pow, mul_assoc, ← mul_pow, hvs', one_pow, mul_one]
          have hcap :
              equivariantOpCap M (equivariantChowCoefficientMap M (s ^ i.toNat)) =
                (equivariantOpCap M (equivariantChowCoefficientMap M s)) ^ i.toNat :=
            (congrArg (equivariantOpCap M)
              (map_pow (equivariantChowCoefficientMap M) s i.toNat)).trans
              (map_pow (equivariantOpCap M) (equivariantChowCoefficientMap M s) i.toNat)
          have h1 := localizedEquivariantChowPushforward_tmul F M iMap hi
            (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat)
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j)
              (i - (i.toNat : ℤ) * 1) w')
          have h2 := equivariantChowTotalMap_lof F M id
            (equivariantChowPushforward F M iMap hi) (i - (i.toNat : ℤ) * 1) w'
          have h4 :
              DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j)
                  (id (i - (i.toNat : ℤ) * 1))
                  (equivariantChowPushforward F M iMap hi (i - (i.toNat : ℤ) * 1) w') =
                DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j)
                  (i - (i.toNat : ℤ) * 1) w :=
            congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j)
              (i - (i.toNat : ℤ) * 1)) hw'
          have hclass :
              equivariantChowTotalMap F M id (equivariantChowPushforward F M iMap hi)
                  (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j)
                    (i - (i.toNat : ℤ) * 1) w') =
                ((equivariantOpCap M (equivariantChowCoefficientMap M s)) ^ i.toNat)
                  (DirectSum.of (fun j => EquivariantChowGroup M j) i y) :=
            h2.trans (h4.trans hw)
          have hc :
              ((equivariantOpCap M (equivariantChowCoefficientMap M s)) ^ i.toNat)
                  (DirectSum.of (fun j => EquivariantChowGroup M j) i y) =
                equivariantOpCap M (equivariantChowCoefficientMap M (s ^ i.toNat))
                  (DirectSum.of (fun j => EquivariantChowGroup M j) i y) :=
            congrArg (fun t => t (DirectSum.of (fun j => EquivariantChowGroup M j) i y))
              hcap.symm
          have hmul :
              algebraMap (EquivariantChowCoefficients.{u} r)
                  (Localization (equivariantChowDenominators.{u} r)) (s ^ i.toNat) *
                  (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat) =
                (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat) *
                  algebraMap (EquivariantChowCoefficients.{u} r)
                    (Localization (equivariantChowDenominators.{u} r)) (s ^ i.toNat) :=
            mul_comm _ _
          refine h1.trans ?_
          refine (congrArg
            (fun t => LocalizedEquivariantChow.tmul M
              (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat) t)
            hclass).trans ?_
          refine (congrArg
            (fun t => LocalizedEquivariantChow.tmul M
              (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat) t)
            hc).trans ?_
          refine (LocalizedEquivariantChow.tmul_algebraMap M (s ^ i.toNat)
            (a * (↑u⁻¹ : Localization (equivariantChowDenominators.{u} r)) ^ i.toNat)
            (DirectSum.of (fun j => EquivariantChowGroup M j) i y)).symm.trans ?_
          refine (congrArg
            (fun t => LocalizedEquivariantChow.tmul M t
              (DirectSum.of (fun j => EquivariantChowGroup M j) i y)) hmul).trans ?_
          exact congrArg
            (fun t => LocalizedEquivariantChow.tmul M t
              (DirectSum.of (fun j => EquivariantChowGroup M j) i y)) ha.symm
      | add x₁ x₂ hx₁ hx₂ =>
          obtain ⟨w₁, hw₁⟩ := hx₁
          obtain ⟨w₂, hw₂⟩ := hx₂
          refine ⟨w₁ + w₂, ?_⟩
          exact (map_add (localizedEquivariantChowPushforward F M iMap hi) w₁ w₂).trans
            ((congrArg₂ (fun u v => u + v) hw₁ hw₂).trans
              (LocalizedEquivariantChow.tmul_add M a x₁ x₂).symm)
  | add x y hx hy =>
      obtain ⟨w₁, hw₁⟩ := hx
      obtain ⟨w₂, hw₂⟩ := hy
      refine ⟨w₁ + w₂, ?_⟩
      exact (map_add (localizedEquivariantChowPushforward F M iMap hi) w₁ w₂).trans
        (congrArg₂ (fun u v => u + v) hw₁ hw₂)

end HodgeAtoms.Stack

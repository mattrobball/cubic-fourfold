module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_coeff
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


set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ

/-- The Laurent value of every branch weight agrees with the value of
its pullback to a refinement, provided the original coordinate is normalized
at both stages. -/
theorem bigJFixed_relabel_character
    (d : T ⟶ T) (hd : GroupScheme.IsIsogeny d) (c e : Λ →+* Laur)
    (χ χ' : Wt) (hχ : d ≫ SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
      SplitTorus.characterGroupSchemeMap (R := ℂ) χ') :
    let w := fun a : Wt => algebraMap (EquivariantChowCoefficients.{0} 1) Λ
      (equivariantChowCharacterGenerator (r := 1) a)
    c (w χ) = LaurentPolynomial.T 1 → e (w χ') = LaurentPolynomial.T 1 →
    ∀ a b : Wt, d ≫ SplitTorus.characterGroupSchemeMap (R := ℂ) a =
      SplitTorus.characterGroupSchemeMap (R := ℂ) b → c (w a) = e (w b) := by
  intro w hc he a b h
  obtain ⟨f,hf⟩ := localizedEquivariantChowIsogenyCoefficientRing d hd
  let j : ULift.{0} (Fin 1) := ⟨0⟩
  let g := Finsupp.single j (1 : ℤ)
  have scale (l : Λ →+* Laur) (x : Wt) : l (w x) = (x j : ℚ) • l (w g) := by
    let L := (l.comp (algebraMap (EquivariantChowCoefficients.{0} 1) Λ)).toAddMonoidHom.toRatLinearMap
    change L (equivariantChowCharacterGenerator (r := 1) x) =
      (x j : ℚ) • L (equivariantChowCharacterGenerator (r := 1) g)
    have hx : x = Finsupp.single j (x j) := by
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i j, Finsupp.single_eq_same]
    conv_lhs => rw [hx]
    refine (congrArg L (characterGenerator_eq_sum (Finsupp.single j (x j)))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (x j : ℚ) • L z) (characterGenerator_eq_sum g)).symm
    unfold g
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Int.cast_one, one_smul, map_smul]
  let l := e.comp f.toRingHom
  have hl : l (w χ) = LaurentPolynomial.T 1 := (congrArg e (hf _ _ hχ)).trans he
  rw [scale c χ] at hc
  rw [scale l χ] at hl
  have hn : (χ j : ℚ) ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    exact (LaurentPolynomial.isUnit_T (R := ℂ) 1).ne_zero hc.symm
  have eq : c (w g) = l (w g) := by
    have hh := congrArg (fun z : Laur => (χ j : ℚ)⁻¹ • z) (hc.trans hl.symm)
    simpa only [inv_smul_smul₀ hn] using hh
  refine Eq.trans ?_ (show l (w a) = e (w b) from congrArg e (hf _ _ h))
  rw [scale c a, scale l a, eq]

end HodgeAtoms

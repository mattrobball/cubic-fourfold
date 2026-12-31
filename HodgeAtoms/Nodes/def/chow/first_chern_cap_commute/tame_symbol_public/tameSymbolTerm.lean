module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.Intersection.Basic
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol

/-!
# Tame symbol sum on a two-dimensional Noetherian normal local domain

For a two-dimensional Noetherian integrally closed local domain `A` with fraction field `K`,
and nonzero elements `f, g ∈ Kˣ`, we define the tame symbol sum

  `Ψ_A(f, g) = ∑_{ht(p) = 1} ord_{A/p}(residue_p(g^{ord_p(f)} / f^{ord_p(g)}))`

over height-one primes `p` of `A`. We establish its bimultiplicativity, skew-symmetry, vanishing
when an argument is a unit of `A`, and vanishing on elements `a, b ∈ A \ {0}` sharing no
height-one prime (via the Herbrand quotient `e_A(b, M) = length(M/bM) - length(M[b])` by
Noetherian induction on `A / (a)`).
-/

public section

open scoped nonZeroDivisors
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow.FirstChernCapCommute

section Defs

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Ring.KrullDimLE 2 A]

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
/-- For a height-one prime `p` of a domain of Krull dimension at most two, `A ⧸ p` has Krull
dimension at most one. -/
theorem krullDimLE_one_quotient_of_height_eq_one (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    Ring.KrullDimLE 1 (A ⧸ p) := by
  rw [Ring.krullDimLE_iff]
  have hle : ringKrullDim A ≤ 2 := Ring.krullDimLE_iff.mp inferInstance
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l => ?_
  by_contra hlt
  push Not at hlt
  have hl2 : 2 ≤ l.length := by
    have : (1 : WithBot ℕ∞) < (l.length : WithBot ℕ∞) := hlt
    exact_mod_cast this
  let lift : PrimeSpectrum (A ⧸ p) →o PrimeSpectrum A :=
    ⟨PrimeSpectrum.comap (Ideal.Quotient.mk p), fun _ _ h => Ideal.comap_mono h⟩
  have hstrict : StrictMono lift :=
    Monotone.strictMono_of_injective lift.monotone
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < lift (l 0) := by
    have hple : (⟨p, ‹_›⟩ : PrimeSpectrum A) ≤ lift (l 0) := by
      intro x hx
      show Ideal.Quotient.mk p x ∈ (l 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact (l 0).asIdeal.zero_mem
    refine lt_of_lt_of_le ?_ hple
    change (⊥ : Ideal A) < p
    rw [bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Ideal.height_bot] at hp
    exact zero_ne_one hp
  let l' : LTSeries (PrimeSpectrum A) :=
    (l.map lift hstrict).cons ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
  have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim A :=
    le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) l'
  have hlen' : l'.length = l.length + 1 :=
    RelSeries.cons_length (l.map lift hstrict) ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
  have h3 : (3 : WithBot ℕ∞) ≤ (l'.length : WithBot ℕ∞) := by
    rw [hlen']
    exact_mod_cast show 3 ≤ l.length + 1 by omega
  have h32 : (3 : WithBot ℕ∞) ≤ 2 := h3.trans (hlen.trans hle)
  exact absurd (show (3 : ℕ) ≤ 2 by exact_mod_cast h32) (by decide)


/-- The `p`-term of the tame symbol sum: `log (Ring.ordFrac (A ⧸ p) (residue_p (g^(ord_p f) / f^(ord_p g))))`
where `A ⧸ p` is Noetherian of Krull dimension at most one (`krullDimLE_one_quotient_of_height_eq_one`)
and the unit is the unique one from `existsUnique_unit_tameRatio`; this also covers the field case
`A ⧸ p` a field where `Ring.ordFrac` is the trivial valuation. -/
noncomputable def tameSymbolTerm (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f g : (FractionRing A)ˣ) : ℤ :=
  haveI : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  haveI : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp
  let u := (existsUnique_unit_tameRatio A p hp f g).choose
  WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
    (IsLocalRing.residue (Localization.AtPrime p) u.val))

/-- The tame symbol sum `Ψ_A(f, g)` over all height-one primes of `A`, indexed by
`CodimensionOnePoint (Spec (CommRingCat.of A))`. -/
noncomputable def tameSymbolSum (f g : (FractionRing A)ˣ) : ℤ :=
  ∑ᶠ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)),
    haveI : p.1.asIdeal.IsPrime := p.1.isPrime
    tameSymbolTerm A p.1.asIdeal
      ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) f g

end Defs

section Properties

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Ring.KrullDimLE 2 A]

/-- Characterization of `tameSymbolTerm` via any unit of `Localization.AtPrime p` mapping to the
tame ratio `g^{ord_p(f)} / f^{ord_p(g)}`. -/
theorem tameSymbolTerm_eq_of_eq (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f g : (FractionRing A)ˣ) (u : (Localization.AtPrime p)ˣ)
    (hu :
      letI : Algebra (Localization.AtPrime p) (FractionRing A) :=
        IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
          p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
      haveI : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
        IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
          (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
      haveI : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
        IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
      haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
      algebraMap (Localization.AtPrime p) (FractionRing A) u =
        (g : FractionRing A) ^
          WithZero.log (Ring.ordFrac (Localization.AtPrime p) (f : FractionRing A)) /
        (f : FractionRing A) ^
          WithZero.log (Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A))) :
    haveI : IsNoetherianRing (A ⧸ p) :=
      isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    haveI : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp
    tameSymbolTerm A p hp f g =
      WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
        (IsLocalRing.residue (Localization.AtPrime p) u.val)) := by
  unfold tameSymbolTerm
  have huniq := (existsUnique_unit_tameRatio A p hp f g).choose_spec.2 u hu
  rw [huniq]

theorem tameSymbolTerm_mul_left (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f₁ f₂ g : (FractionRing A)ˣ) :
    tameSymbolTerm A p hp (f₁ * f₂) g =
      tameSymbolTerm A p hp f₁ g + tameSymbolTerm A p hp f₂ g := by
  let : Algebra (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
      p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
      (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
  have : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp
  set u₁ := (existsUnique_unit_tameRatio A p hp f₁ g).choose
  set u₂ := (existsUnique_unit_tameRatio A p hp f₂ g).choose
  have hu₁ := (existsUnique_unit_tameRatio A p hp f₁ g).choose_spec.1
  have hu₂ := (existsUnique_unit_tameRatio A p hp f₂ g).choose_spec.1
  have hmul : algebraMap (Localization.AtPrime p) (FractionRing A) (u₁ * u₂) =
      (g : FractionRing A) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p)
          ((f₁ * f₂ : (FractionRing A)ˣ) : FractionRing A)) /
      ((f₁ * f₂ : (FractionRing A)ˣ) : FractionRing A) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A)) := by
    rw [Units.val_mul, map_mul, hu₁, hu₂, map_mul,
      WithZero.log_mul ((map_ne_zero _).mpr f₁.ne_zero) ((map_ne_zero _).mpr f₂.ne_zero),
      zpow_add₀ g.ne_zero, mul_zpow, div_mul_div_comm]
  rw [tameSymbolTerm_eq_of_eq A p hp (f₁ * f₂) g (u₁ * u₂) hmul]
  change WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p) (u₁ * u₂).val)) =
    WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p) u₁.val)) +
    WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p) u₂.val))
  rw [Units.val_mul, map_mul, map_mul, WithZero.log_mul]
  · exact (map_ne_zero _).mpr ((u₁.isUnit.map (IsLocalRing.residue _)).ne_zero)
  · exact (map_ne_zero _).mpr ((u₂.isUnit.map (IsLocalRing.residue _)).ne_zero)

theorem tameSymbolTerm_swap (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f g : (FractionRing A)ˣ) :
    tameSymbolTerm A p hp f g = -tameSymbolTerm A p hp g f := by
  let : Algebra (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
      p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
      (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
  have : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp
  set u := (existsUnique_unit_tameRatio A p hp g f).choose
  have hu := (existsUnique_unit_tameRatio A p hp g f).choose_spec.1
  have hinv : algebraMap (Localization.AtPrime p) (FractionRing A) (u⁻¹ : (Localization.AtPrime p)ˣ) =
      (g : FractionRing A) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (f : FractionRing A)) /
      (f : FractionRing A) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A)) := by
    have hmu := map_units_inv (algebraMap (Localization.AtPrime p) (FractionRing A)).toMonoidHom u
    change algebraMap (Localization.AtPrime p) (FractionRing A) (u⁻¹ : (Localization.AtPrime p)ˣ) =
      (algebraMap (Localization.AtPrime p) (FractionRing A) u)⁻¹ at hmu
    rw [hmu, hu, inv_div]
  rw [tameSymbolTerm_eq_of_eq A p hp f g u⁻¹ hinv]
  change WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p) ((u⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p))) =
    -WithZero.log (Ring.ordFrac (A ⧸ p) (K := p.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p) u.val))
  rw [show IsLocalRing.residue (Localization.AtPrime p) ((u⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p) =
      (IsLocalRing.residue (Localization.AtPrime p) u.val)⁻¹ from
    map_units_inv (IsLocalRing.residue (Localization.AtPrime p)).toMonoidHom u,
    map_inv₀, WithZero.log_inv]

theorem tameSymbolTerm_mul_right (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f g₁ g₂ : (FractionRing A)ˣ) :
    tameSymbolTerm A p hp f (g₁ * g₂) =
      tameSymbolTerm A p hp f g₁ + tameSymbolTerm A p hp f g₂ := by
  rw [tameSymbolTerm_swap A p hp f (g₁ * g₂), tameSymbolTerm_mul_left,
    tameSymbolTerm_swap A p hp f g₁, tameSymbolTerm_swap A p hp f g₂]
  ring

theorem tameSymbolTerm_self (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f : (FractionRing A)ˣ) :
    tameSymbolTerm A p hp f f = 0 := by
  have h := tameSymbolTerm_swap A p hp f f
  omega

theorem tameSymbolTerm_hasFiniteSupport (f g : (FractionRing A)ˣ) :
    Function.HasFiniteSupport fun p : TauCeti.AlgebraicGeometry.CodimensionOnePoint
      (Spec (CommRingCat.of A)) =>
      haveI : p.1.asIdeal.IsPrime := p.1.isPrime
      tameSymbolTerm A p.1.asIdeal ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2)
        f g := by
  obtain ⟨f₁, f₂, hf₂, hf⟩ := IsFractionRing.div_surjective (A := A) (f : FractionRing A)
  obtain ⟨g₁, g₂, hg₂, hg⟩ := IsFractionRing.div_surjective (A := A) (g : FractionRing A)
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    apply f.ne_zero
    rw [← hf, h0, map_zero, zero_div]
  have hg₁ : g₁ ≠ 0 := by
    intro h0
    apply g.ne_zero
    rw [← hg, h0, map_zero, zero_div]
  have hf₂0 : f₂ ≠ 0 := nonZeroDivisors.ne_zero hf₂
  have hg₂0 : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂
  set x : A := f₁ * f₂ * g₁ * g₂
  have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hf₁ hf₂0) hg₁) hg₂0
  have hfin : (Ideal.span {x}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A) (Ideal.span {x})
  have hInj : Function.Injective (fun p : TauCeti.AlgebraicGeometry.CodimensionOnePoint
      (Spec (CommRingCat.of A)) => p.1.asIdeal) := by
    intro a b h
    have h1 : a.1 = b.1 := PrimeSpectrum.ext h
    exact Subtype.ext h1
  refine (hfin.preimage hInj.injOn).subset fun p hp => ?_
  have hPrime : p.1.asIdeal.IsPrime := p.1.isPrime
  have hHeight : p.1.asIdeal.height = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2
  let : Algebra (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p.1.asIdeal)
      (FractionRing A) p.1.asIdeal.primeCompl (nonZeroDivisors A)
      p.1.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le
      (Localization.AtPrime p.1.asIdeal) (FractionRing A) p.1.asIdeal.primeCompl
      (nonZeroDivisors A) p.1.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.1.asIdeal.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p.1.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hHeight _
  have : IsNoetherianRing (A ⧸ p.1.asIdeal) :=
    isNoetherianRing_of_surjective A (A ⧸ p.1.asIdeal) (Ideal.Quotient.mk p.1.asIdeal)
      Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p.1.asIdeal) :=
    krullDimLE_one_quotient_of_height_eq_one A p.1.asIdeal hHeight
  have hxp : x ∈ p.1.asIdeal := by
    by_contra hnot
    have h1 : f₁ ∉ p.1.asIdeal := fun h =>
      hnot (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ h)))
    have h2 : f₂ ∉ p.1.asIdeal := fun h =>
      hnot (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ h)))
    have h3 : g₁ ∉ p.1.asIdeal := fun h =>
      hnot (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
    have h4 : g₂ ∉ p.1.asIdeal := fun h => hnot (Ideal.mul_mem_left _ _ h)
    have hord_of_notMem : ∀ r : A, r ∉ p.1.asIdeal →
        Ring.ordFrac (Localization.AtPrime p.1.asIdeal) (algebraMap A (FractionRing A) r) = 1 := by
      intro r hr
      rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1.asIdeal) (FractionRing A)]
      exact Ring.ordFrac_of_isUnit
        ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.1.asIdeal r).mpr hr)
    have hof : Ring.ordFrac (Localization.AtPrime p.1.asIdeal) (f : FractionRing A) = 1 := by
      rw [← hf, map_div₀, hord_of_notMem f₁ h1, hord_of_notMem f₂ h2, div_one]
    have hog : Ring.ordFrac (Localization.AtPrime p.1.asIdeal) (g : FractionRing A) = 1 := by
      rw [← hg, map_div₀, hord_of_notMem g₁ h3, hord_of_notMem g₂ h4, div_one]
    have hzero : tameSymbolTerm A p.1.asIdeal hHeight f g = 0 := by
      rw [tameSymbolTerm_eq_of_eq A p.1.asIdeal hHeight f g 1 (by simp [hof, hog])]
      simp
    exact hp hzero
  refine ⟨⟨hPrime, (Ideal.span_singleton_le_iff_mem _).mpr hxp⟩, fun q ⟨hqP, hxq⟩ hqp => ?_⟩
  by_contra hlt
  have hqlt : q < p.1.asIdeal := lt_of_le_of_ne hqp (fun heq => hlt (heq ▸ le_rfl))
  have hqbot : q ≠ ⊥ := by
    intro h0
    have : x ∈ (⊥ : Ideal A) := h0 ▸ (Ideal.span_singleton_le_iff_mem _).mp hxq
    exact hx0 (Ideal.mem_bot.mp this)
  have hbotlt : (⊥ : Ideal A) < q := bot_lt_iff_ne_bot.mpr hqbot
  have h1 : (⊥ : Ideal A).height + 1 ≤ q.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hbotlt
  have h2 : q.height + 1 ≤ p.1.asIdeal.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hqlt
  have h3 : (2 : ℕ∞) ≤ p.1.asIdeal.height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact bot_le
      _ ≤ q.height + 1 := by gcongr
      _ ≤ p.1.asIdeal.height := h2
  rw [hHeight] at h3
  exact absurd h3 (by decide)

/-- Equivalence between height-one primes of `A` and codimension-one points of `Spec A`. -/
def codimOnePointEquiv (A : Type u) [CommRing A] :
    TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)) ≃
      {p : Ideal A // p.IsPrime ∧ p.height = 1} where
  toFun p := ⟨p.1.asIdeal, p.1.isPrime, (idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2⟩
  invFun q := ⟨⟨q.1, q.2.1⟩, (idealHeight_eq_coheight (CommRingCat.of A) ⟨q.1, q.2.1⟩).symm.trans q.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply PrimeSpectrum.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem tameSymbolTerm_hasFiniteSupport_subtype (f g : (FractionRing A)ˣ) :
    Function.HasFiniteSupport fun p : {p : Ideal A // p.IsPrime ∧ p.height = 1} =>
      haveI : p.1.IsPrime := p.2.1
      tameSymbolTerm A p.1 p.2.2 f g := by
  have h := tameSymbolTerm_hasFiniteSupport (A := A) f g
  let e := codimOnePointEquiv A
  let F : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)) → ℤ :=
    fun p => haveI : p.1.asIdeal.IsPrime := p.1.isPrime;
      tameSymbolTerm A p.1.asIdeal ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) f g
  let G : {p : Ideal A // p.IsPrime ∧ p.height = 1} → ℤ :=
    fun p => haveI : p.1.IsPrime := p.2.1; tameSymbolTerm A p.1 p.2.2 f g
  have hFG : G = F ∘ e.symm := by
    funext p
    rfl
  show Function.HasFiniteSupport G
  rw [hFG]
  have hF : Function.HasFiniteSupport F := h
  have hSupp : Function.support (F ∘ e.symm) = e.symm ⁻¹' Function.support F := rfl
  unfold Function.HasFiniteSupport at *
  rw [hSupp]
  exact hF.preimage (e.symm.injective.injOn)

theorem tameSymbolSum_def (f g : (FractionRing A)ˣ) :
    tameSymbolSum A f g =
      ∑ᶠ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)),
        haveI : p.1.asIdeal.IsPrime := p.1.isPrime
        tameSymbolTerm A p.1.asIdeal
          ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) f g := by
  unfold tameSymbolSum
  rfl

theorem tameSymbolSum_eq_subtype (f g : (FractionRing A)ˣ) :
    tameSymbolSum A f g =
      ∑ᶠ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
        haveI : p.1.IsPrime := p.2.1
        tameSymbolTerm A p.1 p.2.2 f g := by
  unfold tameSymbolSum
  exact (finsum_comp_equiv (codimOnePointEquiv A).symm
    (f := fun p : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)) =>
      haveI : p.1.asIdeal.IsPrime := p.1.isPrime
      tameSymbolTerm A p.1.asIdeal
        ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) f g)).symm

theorem tameSymbolSum_mul_left (f₁ f₂ g : (FractionRing A)ˣ) :
    tameSymbolSum A (f₁ * f₂) g = tameSymbolSum A f₁ g + tameSymbolSum A f₂ g := by
  unfold tameSymbolSum
  simp_rw [tameSymbolTerm_mul_left]
  exact finsum_add_distrib (tameSymbolTerm_hasFiniteSupport A f₁ g)
    (tameSymbolTerm_hasFiniteSupport A f₂ g)

theorem tameSymbolSum_mul_right (f g₁ g₂ : (FractionRing A)ˣ) :
    tameSymbolSum A f (g₁ * g₂) = tameSymbolSum A f g₁ + tameSymbolSum A f g₂ := by
  unfold tameSymbolSum
  simp_rw [tameSymbolTerm_mul_right]
  exact finsum_add_distrib (tameSymbolTerm_hasFiniteSupport A f g₁)
    (tameSymbolTerm_hasFiniteSupport A f g₂)

theorem tameSymbolSum_self (f : (FractionRing A)ˣ) :
    tameSymbolSum A f f = 0 := by
  unfold tameSymbolSum
  simp [tameSymbolTerm_self]

theorem tameSymbolSum_swap (f g : (FractionRing A)ˣ) :
    tameSymbolSum A f g = -tameSymbolSum A g f := by
  unfold tameSymbolSum
  trans ∑ᶠ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec (CommRingCat.of A)),
      -(haveI : p.1.asIdeal.IsPrime := p.1.isPrime;
        tameSymbolTerm A p.1.asIdeal
          ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) g f)
  · refine finsum_congr fun p => ?_
    have : p.1.asIdeal.IsPrime := p.1.isPrime
    exact tameSymbolTerm_swap A p.1.asIdeal
      ((idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2) f g
  · exact finsum_neg_distrib (G := ℤ) _

theorem tameSymbolSum_unit_left (u : Aˣ) (g : (FractionRing A)ˣ) :
    tameSymbolSum A (Units.map (algebraMap A (FractionRing A)).toMonoidHom u) g = 0 := by
  unfold tameSymbolSum
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  have hPrime : p.1.asIdeal.IsPrime := p.1.isPrime
  have hHeight : p.1.asIdeal.height = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of A) p.1).trans p.2
  let : Algebra (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p.1.asIdeal)
      (FractionRing A) p.1.asIdeal.primeCompl (nonZeroDivisors A)
      p.1.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le
      (Localization.AtPrime p.1.asIdeal) (FractionRing A) p.1.asIdeal.primeCompl
      (nonZeroDivisors A) p.1.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p.1.asIdeal) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.1.asIdeal.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p.1.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hHeight _
  have : IsNoetherianRing (A ⧸ p.1.asIdeal) :=
    isNoetherianRing_of_surjective A (A ⧸ p.1.asIdeal) (Ideal.Quotient.mk p.1.asIdeal)
      Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p.1.asIdeal) :=
    krullDimLE_one_quotient_of_height_eq_one A p.1.asIdeal hHeight
  set b := WithZero.log (Ring.ordFrac (Localization.AtPrime p.1.asIdeal) (g : FractionRing A))
  have hu_ord : Ring.ordFrac (Localization.AtPrime p.1.asIdeal)
      ((Units.map (algebraMap A (FractionRing A)).toMonoidHom u : (FractionRing A)ˣ) :
        FractionRing A) = 1 := by
    change Ring.ordFrac (Localization.AtPrime p.1.asIdeal)
      (algebraMap A (FractionRing A) u.val) = 1
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1.asIdeal) (FractionRing A)]
    exact Ring.ordFrac_of_isUnit
      (u.isUnit.map (algebraMap A (Localization.AtPrime p.1.asIdeal)))
  set v : (Localization.AtPrime p.1.asIdeal)ˣ :=
    (Units.map (algebraMap A (Localization.AtPrime p.1.asIdeal)).toMonoidHom u) ^ (-b)
  have hv : algebraMap (Localization.AtPrime p.1.asIdeal) (FractionRing A) v =
      (g : FractionRing A) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p.1.asIdeal)
          ((Units.map (algebraMap A (FractionRing A)).toMonoidHom u : (FractionRing A)ˣ) :
            FractionRing A)) /
      ((Units.map (algebraMap A (FractionRing A)).toMonoidHom u : (FractionRing A)ˣ) :
        FractionRing A) ^ b := by
    rw [hu_ord, WithZero.log_one, zpow_zero, one_div, ← zpow_neg]
    have hmap : Units.map (algebraMap (Localization.AtPrime p.1.asIdeal)
        (FractionRing A)).toMonoidHom v =
        (Units.map (algebraMap A (FractionRing A)).toMonoidHom u) ^ (-b) := by
      simp only [v, map_zpow]
      congr 1
      ext
      exact (IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1.asIdeal)
        (FractionRing A) u.val).symm
    have hval := congrArg Units.val hmap
    simpa [Units.val_zpow_eq_zpow_val] using hval
  rw [tameSymbolTerm_eq_of_eq A p.1.asIdeal hHeight _ g v hv]
  have hres : IsLocalRing.residue (Localization.AtPrime p.1.asIdeal) v.val =
      algebraMap (A ⧸ p.1.asIdeal) p.1.asIdeal.ResidueField
        (((Units.map (Ideal.Quotient.mk p.1.asIdeal).toMonoidHom u) ^ (-b) :
          (A ⧸ p.1.asIdeal)ˣ) : A ⧸ p.1.asIdeal) := by
    have hunit : Units.map (IsLocalRing.residue (Localization.AtPrime p.1.asIdeal)).toMonoidHom v =
        Units.map (algebraMap (A ⧸ p.1.asIdeal) p.1.asIdeal.ResidueField).toMonoidHom
          ((Units.map (Ideal.Quotient.mk p.1.asIdeal).toMonoidHom u) ^ (-b)) := by
      have h1 :
          Units.map (IsLocalRing.residue (Localization.AtPrime p.1.asIdeal)).toMonoidHom
            (Units.map (algebraMap A (Localization.AtPrime p.1.asIdeal)).toMonoidHom u) =
          Units.map (algebraMap (A ⧸ p.1.asIdeal) p.1.asIdeal.ResidueField).toMonoidHom
            (Units.map (Ideal.Quotient.mk p.1.asIdeal).toMonoidHom u) := by
        ext
        exact (Ideal.algebraMap_quotient_residueField_mk p.1.asIdeal u.val).symm
      rw [show v = (Units.map (algebraMap A (Localization.AtPrime p.1.asIdeal)).toMonoidHom u)
          ^ (-b) from rfl, map_zpow, map_zpow, h1]
    exact congrArg Units.val hunit
  rw [hres, Ring.ordFrac_of_isUnit (Units.isUnit _), WithZero.log_one]

theorem tameSymbolSum_unit_right (f : (FractionRing A)ˣ) (u : Aˣ) :
    tameSymbolSum A f (Units.map (algebraMap A (FractionRing A)).toMonoidHom u) = 0 := by
  rw [tameSymbolSum_swap, tameSymbolSum_unit_left, neg_zero]

/-- **Base case (no common height-one prime):** if `a, b ∈ A \ {0}` lie in no common height-one
prime of a two-dimensional Noetherian integrally closed local domain `A`, then `Ψ_A(a, b) = 0`. -/
theorem tameSymbolSum_eq_zero_of_coprime [IsLocalRing A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : ∀ p : Ideal A, p.IsPrime → p.height = 1 → a ∉ p ∨ b ∉ p) :
    tameSymbolSum A
      (Units.mk0 (algebraMap A (FractionRing A) a)
        ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr ha))
      (Units.mk0 (algebraMap A (FractionRing A) b)
        ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hb)) = 0 := by
  classical
  -- Step 1: Helper for short exact sequences of lengths from surjective linear maps.
  have hlen_surj : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      (φ : X →ₗ[A] Y), Function.Surjective φ →
      Module.length A X = Module.length A (LinearMap.ker φ) + Module.length A Y := by
    intro X Y _ _ _ _ φ hφ
    exact Module.length_eq_add_of_exact (LinearMap.ker φ).subtype φ
      Subtype.val_injective hφ (fun x => by simp)
  -- Step 2: Additivity of the Herbrand quotient `length(M/bM) - length(M[b])` on submodules.
  have hherbrand_add : ∀ {M : Type u} [AddCommGroup M] [Module A M] (c : A) (N : Submodule A M),
      Module.length A (N ⧸ LinearMap.range (LinearMap.lsmul A N c)) ≠ ⊤ →
      Module.length A (LinearMap.ker (LinearMap.lsmul A N c)) ≠ ⊤ →
      Module.length A ((M ⧸ N) ⧸ LinearMap.range (LinearMap.lsmul A (M ⧸ N) c)) ≠ ⊤ →
      Module.length A (LinearMap.ker (LinearMap.lsmul A (M ⧸ N) c)) ≠ ⊤ →
      Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M c)) ≠ ⊤ ∧
      Module.length A (LinearMap.ker (LinearMap.lsmul A M c)) ≠ ⊤ ∧
      ((Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M c))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A M c))).toNat : ℤ) =
        (((Module.length A (N ⧸ LinearMap.range (LinearMap.lsmul A N c))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A N c))).toNat : ℤ)) +
        (((Module.length A ((M ⧸ N) ⧸ LinearMap.range (LinearMap.lsmul A (M ⧸ N) c))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A (M ⧸ N) c))).toNat : ℤ)) := by
    intro M _ _ c N hcN hkN hcQ hkQ
    set fM := LinearMap.lsmul A M c
    set fN := LinearMap.lsmul A N c
    set fQ := LinearMap.lsmul A (M ⧸ N) c
    set K : Submodule A M := LinearMap.ker fM
    set R : Submodule A M := LinearMap.range fM
    set L : Submodule A M := Submodule.comap fM N
    set KN : Submodule A M := K ⊓ N
    set RN : Submodule A M := (LinearMap.range fN).map N.subtype
    have hK_le_L : K ≤ L := fun x hx => by
      change c • x ∈ N
      rw [show c • x = 0 from hx]
      exact N.zero_mem
    have hN_le_L : N ≤ L := fun x hx => N.smul_mem c hx
    have hKN_le_L : K ⊔ N ≤ L := sup_le hK_le_L hN_le_L
    have hRN_le_RN : RN ≤ R ⊓ N := by
      rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨x.1, rfl⟩, N.smul_mem c x.2⟩
    -- Identify `K ⊓ N` with `ker fN`.
    have heq_kN : Module.length A KN = Module.length A (LinearMap.ker fN) := by
      refine LinearEquiv.length_eq
        { toFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨y.1.1, congrArg Subtype.val y.2, y.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    -- SES 1: `0 → K ⊓ N → K → (K ⊔ N).map N.mkQ → 0`.
    let φ₁ : K →ₗ[A] (K ⊔ N).map N.mkQ :=
      { toFun := fun x => ⟨N.mkQ x.1, x.1, Submodule.mem_sup_left x.2, rfl⟩
        map_add' := fun x y => by ext; exact map_add N.mkQ x.1 y.1
        map_smul' := fun r x => by ext; exact map_smul N.mkQ r x.1 }
    have hφ₁_surj : Function.Surjective φ₁ := by
      rintro ⟨_, x, hx, rfl⟩
      obtain ⟨k, hk, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
      change N.mkQ k = N.mkQ (k + n)
      rw [map_add]
      simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hn, add_zero]
    have hker₁ : Module.length A (LinearMap.ker φ₁) = Module.length A (LinearMap.ker fN) := by
      rw [← heq_kN]
      refine LinearEquiv.length_eq
        { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero N).mp (congrArg Subtype.val x.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero N).mpr y.2.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hSES1 : Module.length A K =
        Module.length A (LinearMap.ker fN) + Module.length A ((K ⊔ N).map N.mkQ) := by
      rw [hlen_surj φ₁ hφ₁_surj, hker₁]
    -- Identify `L.map N.mkQ` with `ker fQ`.
    have hLmap_eq : L.map N.mkQ = LinearMap.ker fQ := by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hsub : y - x ∈ N := (Submodule.Quotient.eq N).mp hyx
        change c • N.mkQ x = 0
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have : c • x = c • y - c • (y - x) := by rw [smul_sub]; abel
        rw [this]
        exact N.sub_mem hy (N.smul_mem c hsub)
      · intro hx
        change c • N.mkQ x = 0 at hx
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        exact ⟨x, hx, rfl⟩
    -- SES 2: `0 → (K ⊔ N).map N.mkQ → ker fQ → L ⧸ (K ⊔ N).comap L.subtype → 0`.
    let qL := (K ⊔ N).comap L.subtype
    let ψ₂_raw : L →ₗ[A] L ⧸ qL := qL.mkQ
    let φ₂ : LinearMap.ker fQ →ₗ[A] L ⧸ qL :=
      { toFun := fun q =>
          have hmem : q.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ q.2
          ψ₂_raw ⟨hmem.choose, hmem.choose_spec.1⟩
        map_add' := fun q₁ q₂ => by
          have h1 : q₁.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ q₁.2
          have h2 : q₂.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ q₂.2
          have h12 : (q₁ + q₂).1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ (q₁ + q₂).2
          rw [← map_add]
          apply (Submodule.Quotient.eq qL).mpr
          change h12.choose - (h1.choose + h2.choose) ∈ K ⊔ N
          refine Submodule.mem_sup_right ?_
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_add,
            h12.choose_spec.2, h1.choose_spec.2, h2.choose_spec.2]
          simp
        map_smul' := fun r q => by
          have h1 : q.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ q.2
          have hr : (r • q).1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ (r • q).2
          simp only [RingHom.id_apply]
          rw [← map_smul]
          apply (Submodule.Quotient.eq qL).mpr
          change hr.choose - r • h1.choose ∈ K ⊔ N
          refine Submodule.mem_sup_right ?_
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul,
            hr.choose_spec.2, h1.choose_spec.2]
          simp }
    have hφ₂_apply : ∀ (x : L) (hx : N.mkQ x.1 ∈ LinearMap.ker fQ),
        φ₂ ⟨N.mkQ x.1, hx⟩ = ψ₂_raw x := by
      intro x hx
      have h1 : N.mkQ x.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ hx
      apply (Submodule.Quotient.eq qL).mpr
      change h1.choose - x.1 ∈ K ⊔ N
      refine Submodule.mem_sup_right ?_
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h1.choose_spec.2,
        sub_self]
    have hφ₂_surj : Function.Surjective φ₂ := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective qL z
      have hx : N.mkQ x.1 ∈ LinearMap.ker fQ := hLmap_eq ▸ ⟨x.1, x.2, rfl⟩
      exact ⟨⟨N.mkQ x.1, hx⟩, hφ₂_apply x hx⟩
    have hker₂ : Module.length A (LinearMap.ker φ₂) = Module.length A ((K ⊔ N).map N.mkQ) := by
      refine LinearEquiv.length_eq
        { toFun := fun q => ⟨q.1.1, by
            have h1 : q.1.1 ∈ L.map N.mkQ := hLmap_eq.symm ▸ q.1.2
            have hzero : ψ₂_raw ⟨h1.choose, h1.choose_spec.1⟩ = 0 := q.2
            have hmem : h1.choose ∈ K ⊔ N := (Submodule.Quotient.mk_eq_zero qL).mp hzero
            exact ⟨h1.choose, hmem, h1.choose_spec.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun q => ⟨⟨q.1, hLmap_eq ▸ Submodule.map_mono hKN_le_L q.2⟩, by
            obtain ⟨y, hy, hyq⟩ := q.2
            have hyL : y ∈ L := hKN_le_L hy
            have hyker : N.mkQ y ∈ LinearMap.ker fQ := hLmap_eq ▸ ⟨y, hyL, rfl⟩
            have heq : (⟨q.1, hLmap_eq ▸ Submodule.map_mono hKN_le_L q.2⟩ : LinearMap.ker fQ) =
                ⟨N.mkQ y, hyker⟩ := Subtype.ext hyq.symm
            rw [LinearMap.mem_ker, heq, hφ₂_apply ⟨y, hyL⟩ hyker]
            exact (Submodule.Quotient.mk_eq_zero qL).mpr hy⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hSES2 : Module.length A (LinearMap.ker fQ) =
        Module.length A ((K ⊔ N).map N.mkQ) + Module.length A (L ⧸ qL) := by
      rw [hlen_surj φ₂ hφ₂_surj, hker₂]
    -- Isomorphism `L ⧸ qL ≃ₗ[A] (R ⊓ N) ⧸ (RN.comap (R ⊓ N).subtype)`.
    let qRN := RN.comap (R ⊓ N : Submodule A M).subtype
    let θ_raw : L →ₗ[A] ((R ⊓ N : Submodule A M) ⧸ qRN) :=
      { toFun := fun x => qRN.mkQ ⟨c • x.1, ⟨x.1, rfl⟩, x.2⟩
        map_add' := fun x y => by
          rw [← map_add]
          congr 1; ext; exact smul_add c x.1 y.1
        map_smul' := fun r x => by
          rw [← map_smul]
          congr 1; ext; exact smul_comm c r x.1 }
    have hθ_surj : Function.Surjective θ_raw := by
      intro z
      obtain ⟨⟨y, ⟨x, rfl⟩, hyN⟩, rfl⟩ := Submodule.Quotient.mk_surjective qRN z
      exact ⟨⟨x, hyN⟩, rfl⟩
    have hθ_ker : LinearMap.ker θ_raw = qL := by
      ext x
      simp only [LinearMap.mem_ker, θ_raw, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, qRN, Submodule.mem_comap,
        Submodule.coe_subtype, qL]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, hn⟩
        have hsub : x.1 - n.1 ∈ K := by
          change c • (x.1 - n.1) = 0
          rw [smul_sub, sub_eq_zero]
          exact hn.symm
        have : x.1 = (x.1 - n.1) + n.1 := by abel
        rw [this]
        exact Submodule.add_mem_sup hsub n.2
      · intro hx
        obtain ⟨k, hk, n, hn, hkn⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨c • n, N.smul_mem c hn⟩, ⟨⟨n, hn⟩, rfl⟩, ?_⟩
        change c • n = c • x.1
        rw [← hkn, smul_add, show c • k = 0 from hk, zero_add]
    have hiso : Module.length A (L ⧸ qL) = Module.length A ((R ⊓ N : Submodule A M) ⧸ qRN) := by
      rw [← hθ_ker]
      exact (LinearMap.quotKerEquivOfSurjective θ_raw hθ_surj).length_eq
    -- SES 3: `0 → (R ⊓ N) ⧸ qRN → N ⧸ range fN → N ⧸ R.comap N.subtype → 0`.
    let qR_N := R.comap N.subtype
    have hrange_le : LinearMap.range fN ≤ qR_N := by
      rintro n ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    let φ₃ : (N ⧸ LinearMap.range fN) →ₗ[A] (N ⧸ qR_N) :=
      Submodule.mapQ (LinearMap.range fN) qR_N LinearMap.id hrange_le
    have hφ₃_surj : Function.Surjective φ₃ := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective qR_N z
      exact ⟨(LinearMap.range fN).mkQ x, rfl⟩
    have hker₃ : Module.length A (LinearMap.ker φ₃) =
        Module.length A ((R ⊓ N : Submodule A M) ⧸ qRN) := by
      -- Map `R ⊓ N → ker φ₃` sending `⟨y, hyR, hyN⟩ ↦ mkQ ⟨y, hyN⟩`.
      let γ : (R ⊓ N : Submodule A M) →ₗ[A] LinearMap.ker φ₃ :=
        { toFun := fun y => ⟨(LinearMap.range fN).mkQ ⟨y.1, y.2.2⟩, by
            change qR_N.mkQ ⟨y.1, y.2.2⟩ = 0
            exact (Submodule.Quotient.mk_eq_zero qR_N).mpr y.2.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hγ_surj : Function.Surjective γ := by
        rintro ⟨z, hz⟩
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range fN) z
        have hnR : n.1 ∈ R := (Submodule.Quotient.mk_eq_zero qR_N).mp hz
        exact ⟨⟨n.1, hnR, n.2⟩, rfl⟩
      have hγ_ker : LinearMap.ker γ = qRN := by
        ext y
        simp only [LinearMap.mem_ker, γ, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
          ZeroMemClass.coe_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, qRN,
          Submodule.mem_comap, Submodule.coe_subtype, RN, Submodule.mem_map]
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨⟨y.1, y.2.2⟩, ⟨x, hx⟩, rfl⟩
        · rintro ⟨z, hz, hzy⟩
          have : z = ⟨y.1, y.2.2⟩ := Subtype.ext hzy
          exact this ▸ hz
      rw [← hγ_ker]
      exact (LinearMap.quotKerEquivOfSurjective γ hγ_surj).length_eq.symm
    have hSES3 : Module.length A (N ⧸ LinearMap.range fN) =
        Module.length A ((R ⊓ N : Submodule A M) ⧸ qRN) + Module.length A (N ⧸ qR_N) := by
      rw [hlen_surj φ₃ hφ₃_surj, hker₃]
    -- SES 4: `0 → N ⧸ qR_N → M ⧸ R → (M ⧸ N) ⧸ range fQ → 0`.
    let φ₄_raw : M →ₗ[A] ((M ⧸ N) ⧸ LinearMap.range fQ) := (LinearMap.range fQ).mkQ.comp N.mkQ
    have hR_le_ker4 : R ≤ LinearMap.ker φ₄_raw := by
      rintro _ ⟨x, rfl⟩
      change (LinearMap.range fQ).mkQ (N.mkQ (c • x)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨N.mkQ x, (map_smul N.mkQ c x).symm⟩
    let φ₄ : (M ⧸ R) →ₗ[A] ((M ⧸ N) ⧸ LinearMap.range fQ) :=
      Submodule.liftQ R φ₄_raw hR_le_ker4
    have hφ₄_surj : Function.Surjective φ₄ := by
      intro z
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range fQ) z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      exact ⟨R.mkQ x, rfl⟩
    have hker₄ : Module.length A (LinearMap.ker φ₄) = Module.length A (N ⧸ qR_N) := by
      let δ : N →ₗ[A] LinearMap.ker φ₄ :=
        { toFun := fun n => ⟨R.mkQ n.1, by
            change (LinearMap.range fQ).mkQ (N.mkQ n.1) = 0
            have hn : N.mkQ n.1 = 0 := (Submodule.Quotient.mk_eq_zero N).mpr n.2
            rw [hn, map_zero]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hδ_surj : Function.Surjective δ := by
        rintro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R z
        have hmem : N.mkQ x ∈ LinearMap.range fQ := (Submodule.Quotient.mk_eq_zero _).mp hz
        obtain ⟨q, hq⟩ := hmem
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
        have hsub : x - c • y ∈ N := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, ← hq]
          simp [fQ]
        refine ⟨⟨x - c • y, hsub⟩, Subtype.ext ?_⟩
        change R.mkQ (x - c • y) = R.mkQ x
        rw [map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply]
        have hcy : Submodule.Quotient.mk (p := R) (c • y) = 0 :=
          (Submodule.Quotient.mk_eq_zero R).mpr ⟨y, rfl⟩
        rw [hcy, sub_zero]
      have hδ_ker : LinearMap.ker δ = qR_N := by
        ext n
        simp [δ, qR_N, Submodule.Quotient.mk_eq_zero]
      rw [← hδ_ker]
      exact (LinearMap.quotKerEquivOfSurjective δ hδ_surj).length_eq.symm
    have hSES4 : Module.length A (M ⧸ R) =
        Module.length A (N ⧸ qR_N) + Module.length A ((M ⧸ N) ⧸ LinearMap.range fQ) := by
      rw [hlen_surj φ₄ hφ₄_surj, hker₄]
    -- Combine the 4 equations + `hiso` in `ℕ∞` and `ℤ`.
    have hs_fin : Module.length A ((K ⊔ N).map N.mkQ) ≠ ⊤ := by
      intro h; rw [h, top_add] at hSES2; exact hkQ hSES2
    have hd_fin : Module.length A (L ⧸ qL) ≠ ⊤ := by
      intro h; rw [h, add_top] at hSES2; exact hkQ hSES2
    have ht_fin : Module.length A (N ⧸ qR_N) ≠ ⊤ := by
      intro h; rw [h, add_top] at hSES3; exact hcN hSES3
    have hkM_fin : Module.length A K ≠ ⊤ := by
      rw [hSES1]; exact WithTop.add_ne_top.mpr ⟨hkN, hs_fin⟩
    have hcM_fin : Module.length A (M ⧸ R) ≠ ⊤ := by
      rw [hSES4]; exact WithTop.add_ne_top.mpr ⟨ht_fin, hcQ⟩
    refine ⟨hcM_fin, hkM_fin, ?_⟩
    have e1 := congrArg ENat.toNat hSES1
    have e2 := congrArg ENat.toNat hSES2
    have e3 := congrArg ENat.toNat (hiso ▸ hSES3)
    have e4 := congrArg ENat.toNat hSES4
    rw [ENat.toNat_add hkN hs_fin] at e1
    rw [ENat.toNat_add hs_fin hd_fin] at e2
    rw [ENat.toNat_add hd_fin ht_fin] at e3
    rw [ENat.toNat_add ht_fin hcQ] at e4
    omega
  -- Step 3: For any `x, y ∈ A \ {0}` with no common height-one prime, evaluate `herbrand y (A/(x))`.
  have hherbrand_eval : ∀ (x y : A), x ≠ 0 → y ≠ 0 →
      (∀ p : Ideal A, p.IsPrime → p.height = 1 → x ∉ p ∨ y ∉ p) →
      ((Module.length A ((A ⧸ Ideal.span {x}) ⧸
            LinearMap.range (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y))).toNat : ℤ) =
        ∑ᶠ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
          haveI : p.1.IsPrime := p.2.1
          haveI : IsNoetherianRing (A ⧸ p.1) :=
            isNoetherianRing_of_surjective A (A ⧸ p.1) (Ideal.Quotient.mk p.1)
              Ideal.Quotient.mk_surjective
          haveI : Ring.KrullDimLE 1 (A ⧸ p.1) :=
            krullDimLE_one_quotient_of_height_eq_one A p.1 p.2.2
          if x ∈ p.1 then
            ((Ring.ord (Localization.AtPrime p.1) (algebraMap A _ x)).toNat : ℤ) *
              ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 y)).toNat : ℤ)
          else 0 := by
    intro x y hx hy hxy
    -- Finite set of height-one primes containing `x`.
    have hfin_x : ({p : {p : Ideal A // p.IsPrime ∧ p.height = 1} | x ∈ p.1}).Finite := by
      refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A) (Ideal.span {x})).preimage
        (Subtype.val_injective.injOn)).subset fun p hxp => ?_
      refine ⟨⟨p.2.1, (Ideal.span_singleton_le_iff_mem _).mpr hxp⟩, fun q ⟨hqP, hxq⟩ hqp => ?_⟩
      by_contra hlt
      have hqlt : q < p.1 := lt_of_le_of_ne hqp (fun heq => hlt (heq ▸ le_rfl))
      have hqbot : q ≠ ⊥ := fun h0 =>
        hx (Ideal.mem_bot.mp (h0 ▸ (Ideal.span_singleton_le_iff_mem _).mp hxq))
      have h3 : (2 : ℕ∞) ≤ p.1.height := by
        have : p.1.IsPrime := p.2.1
        calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
          _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact bot_le
          _ ≤ q.height + 1 := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hqbot)
          _ ≤ p.1.height := Ideal.height_add_one_le_of_lt_of_isPrime hqlt
      rw [p.2.2] at h3
      exact absurd h3 (by decide)
    let Sx : Finset {p : Ideal A // p.IsPrime ∧ p.height = 1} := hfin_x.toFinset
    -- Prove by Noetherian induction on `N : Submodule A (A ⧸ Ideal.span {x})` for `Q = (A/(x)) ⧸ N`.
    let M0 := A ⧸ Ideal.span {x}
    have hnoeth : IsNoetherian A M0 := isNoetherian_of_surjective (R := A)
      (Ideal.Quotient.mkₐ A (Ideal.span {x})).toLinearMap
      (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
    have : WellFoundedGT (Submodule A M0) := isNoetherian_iff.mp hnoeth
    have hind : ∀ N : Submodule A M0,
        let Q := M0 ⧸ N
        Module.length A (Q ⧸ LinearMap.range (LinearMap.lsmul A Q y)) ≠ ⊤ ∧
        Module.length A (LinearMap.ker (LinearMap.lsmul A Q y)) ≠ ⊤ ∧
        (∀ p ∈ Sx,
          haveI : p.1.IsPrime := p.2.1
          Module.length (Localization.AtPrime p.1) (LocalizedModule p.1.primeCompl Q) ≠ ⊤) ∧
        ((Module.length A (Q ⧸ LinearMap.range (LinearMap.lsmul A Q y))).toNat : ℤ) -
            ((Module.length A (LinearMap.ker (LinearMap.lsmul A Q y))).toNat : ℤ) =
          ∑ p ∈ Sx,
            haveI : p.1.IsPrime := p.2.1
            ((Module.length (Localization.AtPrime p.1) (LocalizedModule p.1.primeCompl Q)).toNat : ℤ) *
              ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 y)).toNat : ℤ) := by
      intro N
      refine wellFounded_gt.induction (C := fun N : Submodule A M0 =>
        let Q := M0 ⧸ N
        Module.length A (Q ⧸ LinearMap.range (LinearMap.lsmul A Q y)) ≠ ⊤ ∧
        Module.length A (LinearMap.ker (LinearMap.lsmul A Q y)) ≠ ⊤ ∧
        (∀ p ∈ Sx,
          haveI : p.1.IsPrime := p.2.1
          Module.length (Localization.AtPrime p.1) (LocalizedModule p.1.primeCompl Q) ≠ ⊤) ∧
        ((Module.length A (Q ⧸ LinearMap.range (LinearMap.lsmul A Q y))).toNat : ℤ) -
            ((Module.length A (LinearMap.ker (LinearMap.lsmul A Q y))).toNat : ℤ) =
          ∑ p ∈ Sx,
            haveI : p.1.IsPrime := p.2.1
            ((Module.length (Localization.AtPrime p.1) (LocalizedModule p.1.primeCompl Q)).toNat : ℤ) *
              ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 y)).toNat : ℤ)) N fun N ih => ?_
      by_cases htop : N = ⊤
      · subst htop
        have hsub : Subsingleton (M0 ⧸ (⊤ : Submodule A M0)) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        have hsub_loc : ∀ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
            have : p.1.IsPrime := p.2.1
            Subsingleton (LocalizedModule p.1.primeCompl (M0 ⧸ (⊤ : Submodule A M0))) := by
          intro p
          have : p.1.IsPrime := p.2.1
          refine ⟨fun u v => ?_⟩
          induction u using LocalizedModule.induction_on with
          | h m s =>
            induction v using LocalizedModule.induction_on with
            | h n t =>
              rw [Subsingleton.elim m 0, Subsingleton.elim n 0]
              simp
        refine ⟨by simp, by simp, fun p _ => by
          have : p.1.IsPrime := p.2.1
          have : Subsingleton (LocalizedModule p.1.primeCompl (M0 ⧸ (⊤ : Submodule A M0))) :=
            hsub_loc p
          simp, by
          simp only [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, sub_self]
          symm
          refine Finset.sum_eq_zero fun p _ => ?_
          have : p.1.IsPrime := p.2.1
          have : Subsingleton (LocalizedModule p.1.primeCompl (M0 ⧸ (⊤ : Submodule A M0))) :=
            hsub_loc p
          simp⟩
      -- `N < ⊤`, so `Q = M0 ⧸ N` is nontrivial; pick a maximal annihilator `p = ann(z)`.
      set Q := M0 ⧸ N
      have hne : ∃ z : Q, z ≠ 0 := by
        by_contra! h0
        apply htop
        rw [eq_top_iff]
        intro m _
        exact (Submodule.Quotient.mk_eq_zero N).mp (h0 (N.mkQ m))
      let annSet : Set (Ideal A) := {I | ∃ z : Q, z ≠ 0 ∧ I = Submodule.annihilator (Submodule.span A {z})}
      have hann_ne : annSet.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        exact ⟨_, z, hz, rfl⟩
      obtain ⟨p, ⟨z, hz0, rfl⟩, hpmax⟩ := set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing A› annSet hann_ne
      set p := Submodule.annihilator (Submodule.span A {z})
      have hp_mem : ∀ r : A, r ∈ p ↔ r • z = 0 := by
        intro r
        rw [Submodule.mem_annihilator_span_singleton]
      have hp_ne_top : p ≠ ⊤ := by
        intro h1
        exact hz0 (by simpa using (hp_mem 1).mp (h1 ▸ Submodule.mem_top))
      have hp_prime : p.IsPrime := by
        refine ⟨hp_ne_top, fun {r s} hrs => ?_⟩
        by_contra! hnot
        have hs0 : s • z ≠ 0 := fun h => hnot.2 ((hp_mem s).mpr h)
        have hle : p ≤ Submodule.annihilator (Submodule.span A {s • z}) := by
          intro t ht
          rw [Submodule.mem_annihilator_span_singleton, smul_comm, (hp_mem t).mp ht, smul_zero]
        have heq : p = Submodule.annihilator (Submodule.span A {s • z}) := by
          by_contra hneq
          exact hpmax _ ⟨s • z, hs0, rfl⟩ (lt_of_le_of_ne hle hneq)
        have hr_in : r ∈ Submodule.annihilator (Submodule.span A {s • z}) := by
          rw [Submodule.mem_annihilator_span_singleton, ← mul_smul]
          exact (hp_mem (r * s)).mp hrs
        exact hnot.1 (heq ▸ hr_in)
      have hxp : x ∈ p := by
        rw [hp_mem]
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective m
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        have : x • Ideal.Quotient.mk (Ideal.span {x}) a0 = 0 := by
          change Ideal.Quotient.mk (Ideal.span {x}) x * Ideal.Quotient.mk (Ideal.span {x}) a0 = 0
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.mpr ⟨a0, rfl⟩
        rw [this]
        exact N.zero_mem
      -- Let `Lsub = span {z} ≤ Q`, isomorphic to `A ⧸ p`, and `Q ⧸ Lsub ≃ M0 ⧸ N'` with `N < N'`.
      let Lsub : Submodule A Q := Submodule.span A {z}
      let N' : Submodule A M0 := Lsub.comap N.mkQ
      have hNlt : N < N' := by
        refine lt_of_le_of_ne (fun m hm => ?_) (fun heq => ?_)
        · change N.mkQ m ∈ Lsub
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hm]
          exact Lsub.zero_mem
        · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective N z
          have hmN' : m ∈ N' := by
            change N.mkQ m ∈ Lsub
            rw [Submodule.mkQ_apply, hm]
            exact Submodule.subset_span (Set.mem_singleton z)
          exact hz0 (hm ▸ (Submodule.Quotient.mk_eq_zero N).mpr (heq ▸ hmN'))
      -- Linear equivalence `Lsub ≃ₗ[A] A ⧸ p`.
      let ψ_L : A →ₗ[A] Lsub :=
        { toFun := fun r => ⟨r • z, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
          map_add' := fun r s => Subtype.ext (add_smul r s z)
          map_smul' := fun r s => Subtype.ext (mul_smul r s z) }
      have hψ_surj : Function.Surjective ψ_L := by
        rintro ⟨w, hw⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨r, rfl⟩
      have hψ_ker : LinearMap.ker ψ_L = p := by
        ext r
        simp [ψ_L, hp_mem]
      let eL : (A ⧸ p) ≃ₗ[A] Lsub :=
        (Submodule.quotEquivOfEq p (LinearMap.ker ψ_L) hψ_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective ψ_L hψ_surj)
      -- Linear equivalence `M0 ⧸ N' ≃ₗ[A] Q ⧸ Lsub`.
      have hker_comp : LinearMap.ker (Lsub.mkQ.comp N.mkQ) = N' := by
        ext m
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, N', Submodule.mem_comap]
        rfl
      let eQ' : (M0 ⧸ N') ≃ₗ[A] (Q ⧸ Lsub) :=
        (Submodule.quotEquivOfEq N' (LinearMap.ker (Lsub.mkQ.comp N.mkQ)) hker_comp.symm).trans
          (LinearMap.quotKerEquivOfSurjective (Lsub.mkQ.comp N.mkQ)
            (Lsub.mkQ_surjective.comp N.mkQ_surjective))
      -- Apply induction hypothesis to `N'`.
      obtain ⟨hcN', hkN', hlocN', hsumN'⟩ := ih N' hNlt
      -- Transport IH from `M0 ⧸ N'` to `Q ⧸ Lsub` via `eQ'`.
      have htrans_herbrand : ∀ {U V : Type u} [AddCommGroup U] [Module A U]
          [AddCommGroup V] [Module A V] (e : U ≃ₗ[A] V),
          Module.length A (U ⧸ LinearMap.range (LinearMap.lsmul A U y)) =
            Module.length A (V ⧸ LinearMap.range (LinearMap.lsmul A V y)) ∧
          Module.length A (LinearMap.ker (LinearMap.lsmul A U y)) =
            Module.length A (LinearMap.ker (LinearMap.lsmul A V y)) := by
        intro U V _ _ _ _ e
        constructor
        · refine LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ e ?_)
          ext v
          constructor
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
            exact ⟨e u, (map_smul e y u).symm⟩
          · rintro ⟨w, rfl⟩
            refine ⟨y • e.symm w, ⟨e.symm w, rfl⟩, ?_⟩
            change e (y • e.symm w) = y • w
            rw [map_smul, e.apply_symm_apply]
        · refine LinearEquiv.length_eq
            { toFun := fun u => ⟨e u.1, by
                change y • e u.1 = 0
                rw [← map_smul, show y • u.1 = 0 from u.2, map_zero]⟩
              map_add' := fun _ _ => Subtype.ext (map_add e _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
              invFun := fun v => ⟨e.symm v.1, by
                change y • e.symm v.1 = 0
                rw [← map_smul, show y • v.1 = 0 from v.2, map_zero]⟩
              left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
              right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
      have hloc_map_mk : ∀ (q : Ideal A) [q.IsPrime]
          {U V : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
          (g : U →ₗ[A] V) (u : U) (s : q.primeCompl),
          IsLocalizedModule.mapExtendScalars q.primeCompl (LocalizedModule.mkLinearMap _ _)
            (LocalizedModule.mkLinearMap _ _) (Localization.AtPrime q) g
            (LocalizedModule.mk u s) = LocalizedModule.mk (g u) s := by
        intro q _ U V _ _ _ _ g u s
        have h1 : LocalizedModule.mk u s =
            Localization.mk 1 s • LocalizedModule.mkLinearMap q.primeCompl U u := by
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
        rw [h1, map_smul, IsLocalizedModule.mapExtendScalars_apply_apply,
          IsLocalizedModule.map_apply, LocalizedModule.mkLinearMap_apply,
          LocalizedModule.mk_smul_mk, one_smul, mul_one]
      have htrans_loc : ∀ (q : Ideal A) [q.IsPrime]
          {U V : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
          (e : U ≃ₗ[A] V),
          Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl U) =
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl V) := by
        intro q _ U V _ _ _ _ e
        let f1' : LocalizedModule q.primeCompl U →ₗ[Localization.AtPrime q]
            LocalizedModule q.primeCompl V :=
          IsLocalizedModule.mapExtendScalars q.primeCompl (LocalizedModule.mkLinearMap _ _)
            (LocalizedModule.mkLinearMap _ _) (Localization.AtPrime q) (e : U →ₗ[A] V)
        let f2' : LocalizedModule q.primeCompl V →ₗ[Localization.AtPrime q]
            LocalizedModule q.primeCompl U :=
          IsLocalizedModule.mapExtendScalars q.primeCompl (LocalizedModule.mkLinearMap _ _)
            (LocalizedModule.mkLinearMap _ _) (Localization.AtPrime q) (e.symm : V →ₗ[A] U)
        refine LinearEquiv.length_eq (LinearEquiv.ofLinearMap f1' f2' ?_ ?_)
        · ext z
          induction z using LocalizedModule.induction_on with
          | h v s =>
            change f1' (f2' (LocalizedModule.mk v s)) = LocalizedModule.mk v s
            rw [hloc_map_mk q (e.symm : V →ₗ[A] U) v s, hloc_map_mk q (e : U →ₗ[A] V) _ s]
            simp
        · ext z
          induction z using LocalizedModule.induction_on with
          | h u s =>
            change f2' (f1' (LocalizedModule.mk u s)) = LocalizedModule.mk u s
            rw [hloc_map_mk q (e : U →ₗ[A] V) u s, hloc_map_mk q (e.symm : V →ₗ[A] U) _ s]
            simp
      -- Helper: quotient of a ring by a maximal ideal has length `1`.
      have hlen_max_quot : ∀ {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal],
          Module.length R (R ⧸ m) = 1 := by
        intro R _ m hm
        have hsimple : IsSimpleModule R (R ⧸ m) :=
          { exists_pair_ne := ⟨⊥, ⊤, by
              intro hbot
              have h1 : (1 : R ⧸ m) ∈ (⊥ : Submodule R (R ⧸ m)) := hbot ▸ Submodule.mem_top
              have h10 : (1 : R ⧸ m) = 0 := (Submodule.mem_bot R).mp h1
              exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m
                (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)⟩
            eq_bot_or_eq_top := fun K => by
              by_cases hK : K = ⊤
              · exact Or.inr hK
              · left
                have hKcomap : m ≤ Submodule.comap (Ideal.Quotient.mkₐ R m).toLinearMap K := by
                  intro r hr
                  change Ideal.Quotient.mk m r ∈ K
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
                  exact K.zero_mem
                have hKne : Submodule.comap (Ideal.Quotient.mkₐ R m).toLinearMap K ≠ ⊤ := by
                  intro htop
                  apply hK
                  rw [eq_top_iff]
                  intro q _
                  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
                  have hr : r ∈ Submodule.comap (Ideal.Quotient.mkₐ R m).toLinearMap K :=
                    htop ▸ Submodule.mem_top
                  exact hr
                have hKeq : Submodule.comap (Ideal.Quotient.mkₐ R m).toLinearMap K = m :=
                  (hm.eq_of_le hKne hKcomap).symm
                rw [eq_bot_iff]
                intro q hq
                obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
                have hr : r ∈ m := hKeq ▸ hq
                exact (Submodule.mem_bot R).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hr) }
        exact Module.length_eq_one R (R ⧸ m)
      -- Compute Herbrand quotient and localized lengths on `A ⧸ p`.
      have hAp :
          Module.length A ((A ⧸ p) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ p) y)) ≠ ⊤ ∧
          Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ p) y)) ≠ ⊤ ∧
          (∀ q ∈ Sx,
            haveI : q.1.IsPrime := q.2.1
            Module.length (Localization.AtPrime q.1) (LocalizedModule q.1.primeCompl (A ⧸ p)) ≠ ⊤) ∧
          ((Module.length A ((A ⧸ p) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ p) y))).toNat : ℤ) -
              ((Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ p) y))).toNat : ℤ) =
            ∑ q ∈ Sx,
              haveI : q.1.IsPrime := q.2.1
              ((Module.length (Localization.AtPrime q.1) (LocalizedModule q.1.primeCompl (A ⧸ p))).toNat : ℤ) *
                ((Ring.ord (A ⧸ q.1) (Ideal.Quotient.mk q.1 y)).toNat : ℤ) := by
        have hp_ne_bot : p ≠ ⊥ := fun h0 => hx (Ideal.mem_bot.mp (h0 ▸ hxp))
        have hp_ht_ge1 : (1 : ℕ∞) ≤ p.height := by
          calc (1 : ℕ∞) = 0 + 1 := by norm_num
            _ ≤ (⊥ : Ideal A).height + 1 := by gcongr; exact bot_le
            _ ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp_ne_bot)
        -- Helper: `(A ⧸ p)_q` is zero whenever `¬ (p ≤ q)`.
        have hloc_zero : ∀ (q : Ideal A) [q.IsPrime], ¬ (p ≤ q) →
            Subsingleton (LocalizedModule q.primeCompl (A ⧸ p)) := by
          intro q _ hnot
          obtain ⟨s, hsp, hsq⟩ : ∃ s ∈ p, s ∉ q := by
            by_contra! hall
            exact hnot hall
          refine ⟨fun u v => ?_⟩
          have h0 : ∀ w : LocalizedModule q.primeCompl (A ⧸ p), w = 0 := fun w => by
            induction w using LocalizedModule.induction_on with
            | h m t =>
              rw [show (0 : LocalizedModule q.primeCompl (A ⧸ p)) = LocalizedModule.mk 0 1 from
                (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
              refine ⟨⟨s, hsq⟩, ?_⟩
              simp only [Submonoid.smul_def, one_smul, smul_zero]
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
              change Ideal.Quotient.mk p s * Ideal.Quotient.mk p r = 0
              rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right _ _ hsp
          rw [h0 u, h0 v]
        -- Helper: `(A ⧸ p)_p` has length `1` over `Localization.AtPrime p`.
        have hloc_self : Module.length (Localization.AtPrime p)
            (LocalizedModule p.primeCompl (A ⧸ p)) = 1 := by
          let φ : Localization.AtPrime p →ₗ[Localization.AtPrime p]
              LocalizedModule p.primeCompl (A ⧸ p) :=
            IsLocalizedModule.mapExtendScalars p.primeCompl
              (Algebra.linearMap A (Localization.AtPrime p))
              (LocalizedModule.mkLinearMap p.primeCompl (A ⧸ p))
              (Localization.AtPrime p) (Ideal.Quotient.mkₐ A p).toLinearMap
          have hφ_mk : ∀ (r : A) (s : p.primeCompl),
              φ (IsLocalization.mk' (Localization.AtPrime p) r s) =
                LocalizedModule.mk (Ideal.Quotient.mk p r) s := by
            intro r s
            have hmk : IsLocalization.mk' (Localization.AtPrime p) r s =
                IsLocalization.mk' (Localization.AtPrime p) 1 s •
                  algebraMap A (Localization.AtPrime p) r := by
              rw [smul_eq_mul, ← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) r,
                ← IsLocalization.mk'_mul, one_mul, mul_one]
            rw [hmk, map_smul]
            change IsLocalization.mk' (Localization.AtPrime p) 1 s •
                φ (Algebra.linearMap A (Localization.AtPrime p) r) = _
            rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply,
              LocalizedModule.mkLinearMap_apply]
            simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
            rw [show IsLocalization.mk' (Localization.AtPrime p) 1 s = Localization.mk 1 s from
              (congrFun (congrFun Localization.mk_eq_mk' 1) s).symm, LocalizedModule.mk_smul_mk, one_smul, mul_one]
          have hφ_surj : Function.Surjective φ := by
            intro z
            induction z using LocalizedModule.induction_on with
            | h m s =>
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
              exact ⟨IsLocalization.mk' (Localization.AtPrime p) r s, hφ_mk r s⟩
          have hφ_ker : LinearMap.ker φ = IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
            ext z
            obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
            rw [LinearMap.mem_ker, hφ_mk r s,
              show (0 : LocalizedModule p.primeCompl (A ⧸ p)) = LocalizedModule.mk 0 1 from
                (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
            have hmem_max : IsLocalization.mk' (Localization.AtPrime p) r s ∈
                IsLocalRing.maximalIdeal (Localization.AtPrime p) ↔ r ∈ p := by
              have hunit_s : IsUnit (IsLocalization.mk' (Localization.AtPrime p) 1 s) :=
                isUnit_iff_exists_inv.mpr ⟨algebraMap A (Localization.AtPrime p) s.1, by
                  rw [← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) s.1,
                    ← IsLocalization.mk'_mul, one_mul, mul_one, IsLocalization.mk'_self]⟩
              have hmk_eq : IsLocalization.mk' (Localization.AtPrime p) r s =
                  IsLocalization.mk' (Localization.AtPrime p) 1 s *
                    algebraMap A (Localization.AtPrime p) r := by
                rw [← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) r,
                  ← IsLocalization.mk'_mul, one_mul, mul_one]
              rw [hmk_eq, Ideal.unit_mul_mem_iff_mem _ hunit_s,
                IsLocalization.AtPrime.to_map_mem_maximal_iff _ p r]
            rw [hmem_max]
            constructor
            · rintro ⟨t, ht⟩
              have htr : t.1 * r ∈ p := by
                rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
                have ht' : t.1 • Ideal.Quotient.mk p r = 0 := by
                  simpa [Submonoid.smul_def] using ht
                exact ht'
              exact (hp_prime.mem_or_mem htr).resolve_left t.2
            · intro hr
              exact ⟨1, by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]⟩
          rw [← (LinearMap.quotKerEquivOfSurjective φ hφ_surj).length_eq, hφ_ker]
          exact hlen_max_quot (IsLocalRing.maximalIdeal (Localization.AtPrime p))
        by_cases hp1 : p.height = 1
        · -- Case 1: `p.height = 1`, so `p ∈ Sx` and `y ∉ p`.
          have hyp : y ∉ p := (hxy p hp_prime hp1).resolve_left (not_not.mpr hxp)
          have hker0 : LinearMap.ker (LinearMap.lsmul A (A ⧸ p) y) = ⊥ := by
            rw [eq_bot_iff]
            intro q hq
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            change Ideal.Quotient.mk p y * Ideal.Quotient.mk p r = 0 at hq
            rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hq
            exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hp_prime.mem_or_mem hq).resolve_left hyp)
          have hcoker_eq : Module.length A ((A ⧸ p) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ p) y)) =
              Ring.ord (A ⧸ p) (Ideal.Quotient.mk p y) := by
            let ψq : (A ⧸ p) →ₗ[A] ((A ⧸ p) ⧸ Ideal.span {Ideal.Quotient.mk p y}) :=
              (Ideal.Quotient.mkₐ (A ⧸ p) (Ideal.span {Ideal.Quotient.mk p y})).toLinearMap.restrictScalars A
            have hψq_surj : Function.Surjective ψq := Ideal.Quotient.mk_surjective
            have hψq_ker : LinearMap.ker ψq = LinearMap.range (LinearMap.lsmul A (A ⧸ p) y) := by
              ext q
              simp only [LinearMap.mem_ker, LinearMap.mem_range, ψq, LinearMap.coe_restrictScalars,
                AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
                Ideal.mem_span_singleton]
              constructor
              · rintro ⟨w, hw⟩
                exact ⟨w, hw.symm⟩
              · rintro ⟨w, rfl⟩
                exact ⟨w, rfl⟩
            have heq_len : Module.length A ((A ⧸ p) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ p) y)) =
                Module.length A ((A ⧸ p) ⧸ Ideal.span {Ideal.Quotient.mk p y}) :=
              LinearEquiv.length_eq
                ((Submodule.quotEquivOfEq _ _ hψq_ker.symm).trans
                  (LinearMap.quotKerEquivOfSurjective ψq hψq_surj))
            rw [heq_len]
            exact Module.length_eq_of_surjective (R := A ⧸ p) (S := A)
              (M := (A ⧸ p) ⧸ Ideal.span {Ideal.Quotient.mk p y}) Ideal.Quotient.mk_surjective
          have : IsNoetherianRing (A ⧸ p) :=
            isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p)
              Ideal.Quotient.mk_surjective
          have : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp1
          have hybar0 : Ideal.Quotient.mk p y ≠ 0 :=
            fun h => hyp (Ideal.Quotient.eq_zero_iff_mem.mp h)
          have hord_fin : Ring.ord (A ⧸ p) (Ideal.Quotient.mk p y) ≠ ⊤ :=
            Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hybar0)
          have hp_mem_Sx : (⟨p, hp_prime, hp1⟩ : {q : Ideal A // q.IsPrime ∧ q.height = 1}) ∈ Sx :=
            hfin_x.mem_toFinset.mpr hxp
          have hq_ne : ∀ q ∈ Sx, q ≠ ⟨p, hp_prime, hp1⟩ →
              have : q.1.IsPrime := q.2.1
              Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := by
            intro q _ hne
            have : q.1.IsPrime := q.2.1
            refine hloc_zero q.1 fun hle => hne (Subtype.ext ?_)
            by_contra hneq
            have hlt : p < q.1 := lt_of_le_of_ne hle (Ne.symm hneq)
            have h2 : (2 : ℕ∞) ≤ q.1.height := by
              calc (2 : ℕ∞) = 1 + 1 := by norm_num
                _ = p.height + 1 := by rw [hp1]
                _ ≤ q.1.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
            rw [q.2.2] at h2
            exact absurd h2 (by decide)
          refine ⟨by rw [hcoker_eq]; exact hord_fin, by rw [hker0]; simp, fun q hq => ?_, ?_⟩
          · by_cases heq : q = ⟨p, hp_prime, hp1⟩
            · subst heq; rw [hloc_self]; simp
            · have : q.1.IsPrime := q.2.1
              have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_ne q hq heq
              simp
          · rw [hcoker_eq, hker0]
            simp only [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, sub_zero]
            rw [Finset.sum_eq_single ⟨p, hp_prime, hp1⟩]
            · rw [hloc_self]; simp
            · intro q hq hne
              have : q.1.IsPrime := q.2.1
              have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_ne q hq hne
              simp
            · intro hnot; exact absurd hp_mem_Sx hnot
        · -- Case 2: `p.height ≠ 1`, so `p.height ≥ 2`, hence `p = maximalIdeal A` is maximal!
          have hp_eq_max : p = IsLocalRing.maximalIdeal A := by
            by_contra hne
            have hlt : p < IsLocalRing.maximalIdeal A :=
              lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_ne_top) hne
            have hp2 : (2 : ℕ∞) ≤ p.height := by
              have hne1 : p.height ≠ 1 := hp1
              rcases eq_or_lt_of_le hp_ht_ge1 with h1 | hgt
              · exact absurd h1.symm hne1
              · exact Order.add_one_le_of_lt hgt
            have hm3 : (3 : ℕ∞) ≤ (IsLocalRing.maximalIdeal A).height := by
              calc (3 : ℕ∞) = 2 + 1 := by norm_num
                _ ≤ p.height + 1 := by gcongr
                _ ≤ (IsLocalRing.maximalIdeal A).height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
            have hle2 : ((IsLocalRing.maximalIdeal A).height : WithBot ℕ∞) ≤ 2 :=
              Ideal.height_le_ringKrullDim_of_isPrime.trans (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 2 A›)
            have h32 : (3 : WithBot ℕ∞) ≤ 2 := (WithBot.coe_le_coe.mpr hm3).trans hle2
            exact absurd (show (3 : ℕ) ≤ 2 by exact_mod_cast h32) (by decide)
          have hp_max : p.IsMaximal := hp_eq_max ▸ IsLocalRing.maximalIdeal.isMaximal A
          have hlen1 : Module.length A (A ⧸ p) = 1 := hlen_max_quot p
          have hq_zero : ∀ q ∈ Sx,
              have : q.1.IsPrime := q.2.1
              Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := by
            intro q _
            have : q.1.IsPrime := q.2.1
            refine hloc_zero q.1 fun hle => ?_
            have heq : p = q.1 := hp_max.eq_of_le q.2.1.ne_top hle
            exact hp1 (heq ▸ q.2.2)
          -- On the simple module `A ⧸ p`, `lsmul y` is either `0` (so `ker = ⊤, coker = ⊤`) or bijective (`0, 0`).
          by_cases hyp : y ∈ p
          · have hzero : LinearMap.lsmul A (A ⧸ p) y = 0 := by
              refine LinearMap.ext fun q => ?_
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
              change Ideal.Quotient.mk p y * Ideal.Quotient.mk p r = 0
              rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right r p hyp
            rw [hzero, LinearMap.range_zero, LinearMap.ker_zero]
            have hbot : Module.length A ((A ⧸ p) ⧸ (⊥ : Submodule A (A ⧸ p))) = 1 := by
              rw [(Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, hlen1]
            have htop_len : Module.length A (⊤ : Submodule A (A ⧸ p)) = 1 := by
              rw [Submodule.topEquiv.length_eq, hlen1]
            refine ⟨by rw [hbot]; simp, by rw [htop_len]; simp, fun q hq => by
              have : q.1.IsPrime := q.2.1
              have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_zero q hq
              simp, ?_⟩
            rw [hbot, htop_len]
            simp only [ENat.toNat_one, Nat.cast_one, sub_self]
            symm
            refine Finset.sum_eq_zero fun q hq => ?_
            have : q.1.IsPrime := q.2.1
            have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_zero q hq
            simp
          · have hker0 : LinearMap.ker (LinearMap.lsmul A (A ⧸ p) y) = ⊥ := by
              rw [eq_bot_iff]
              intro q hq
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
              change Ideal.Quotient.mk p y * Ideal.Quotient.mk p r = 0 at hq
              rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hq
              exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hp_prime.mem_or_mem hq).resolve_left hyp)
            have hrange_top : LinearMap.range (LinearMap.lsmul A (A ⧸ p) y) = ⊤ := by
              rw [eq_top_iff]
              intro q _
              have hne0 : Ideal.Quotient.mk p y ≠ 0 :=
                fun h => hyp (Ideal.Quotient.eq_zero_iff_mem.mp h)
              let : Field (A ⧸ p) := Ideal.Quotient.field p
              exact ⟨(Ideal.Quotient.mk p y)⁻¹ * q, by
                change Ideal.Quotient.mk p y * ((Ideal.Quotient.mk p y)⁻¹ * q) = q
                rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]⟩
            rw [hrange_top, hker0]
            have hqsub : Subsingleton ((A ⧸ p) ⧸ (⊤ : Submodule A (A ⧸ p))) :=
              Submodule.Quotient.subsingleton_iff.mpr rfl
            refine ⟨by simp, by simp, fun q hq => by
              have : q.1.IsPrime := q.2.1
              have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_zero q hq
              simp, ?_⟩
            simp only [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, sub_self]
            symm
            refine Finset.sum_eq_zero fun q hq => ?_
            have : q.1.IsPrime := q.2.1
            have : Subsingleton (LocalizedModule q.1.primeCompl (A ⧸ p)) := hq_zero q hq
            simp
      -- Combine `Lsub ≃ A ⧸ p` and `Q ⧸ Lsub ≃ M0 ⧸ N'` using `hherbrand_add` and `LocalizedModule.map_exact`.
      obtain ⟨hcAp, hkAp, hlocAp, hsumAp⟩ := hAp
      have ⟨hcL_eq, hkL_eq⟩ := htrans_herbrand eL
      have ⟨hcQ_eq, hkQ_eq⟩ := htrans_herbrand eQ'
      obtain ⟨hcQ_fin, hkQ_fin, hherb_eq⟩ := hherbrand_add y Lsub
        (hcL_eq ▸ hcAp) (hkL_eq ▸ hkAp) (hcQ_eq ▸ hcN') (hkQ_eq ▸ hkN')
      have hloc_add : ∀ (q : Ideal A) [q.IsPrime],
          Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl Q) =
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl (A ⧸ p)) +
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl (M0 ⧸ N')) := by
        intro q _
        rw [htrans_loc q eL, htrans_loc q eQ']
        let f1 := IsLocalizedModule.mapExtendScalars q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl Lsub)
          (LocalizedModule.mkLinearMap q.primeCompl Q)
          (Localization.AtPrime q) Lsub.subtype
        let f2 := IsLocalizedModule.mapExtendScalars q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl Q)
          (LocalizedModule.mkLinearMap q.primeCompl (Q ⧸ Lsub))
          (Localization.AtPrime q) Lsub.mkQ
        have hex : Function.Exact f1 f2 :=
          LocalizedModule.map_exact q.primeCompl Lsub.subtype Lsub.mkQ
            (LinearMap.exact_subtype_mkQ Lsub)
        have hinj : Function.Injective f1 := by
          intro x y hxy
          suffices x - y = 0 from sub_eq_zero.mp this
          have hz : f1 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
          generalize x - y = z at hz ⊢
          induction z using LocalizedModule.induction_on with
          | h u s =>
            rw [hloc_map_mk q Lsub.subtype u s] at hz
            change LocalizedModule.mk u.1 s = 0 at hz
            rw [show (0 : LocalizedModule q.primeCompl Q) = LocalizedModule.mk 0 1 from
              (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq] at hz
            rw [show (0 : LocalizedModule q.primeCompl Lsub) = LocalizedModule.mk 0 1 from
              (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
            obtain ⟨t, ht⟩ := hz
            exact ⟨t, Subtype.ext (by simpa [Submonoid.smul_def] using ht)⟩
        have hsurj : Function.Surjective f2 := by
          intro z
          induction z using LocalizedModule.induction_on with
          | h v s =>
            obtain ⟨u, rfl⟩ := Lsub.mkQ_surjective v
            exact ⟨LocalizedModule.mk u s, hloc_map_mk q Lsub.mkQ u s⟩
        exact Module.length_eq_add_of_exact f1 f2 hinj hsurj hex
      refine ⟨hcQ_fin, hkQ_fin, fun q hq => by
        have : q.1.IsPrime := q.2.1
        rw [hloc_add q.1]; exact WithTop.add_ne_top.mpr ⟨hlocAp q hq, hlocN' q hq⟩, ?_⟩
      rw [hherb_eq, ← hcL_eq, ← hkL_eq, ← hcQ_eq, ← hkQ_eq, hsumAp, hsumN', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have : q.1.IsPrime := q.2.1
      have hnat := congrArg ENat.toNat (hloc_add q.1)
      rw [ENat.toNat_add (hlocAp q hq) (hlocN' q hq)] at hnat
      rw [hnat]
      push_cast
      ring
    -- Apply `hind ⊥` and identify `M0 ⧸ ⊥ ≃ M0 = A ⧸ (x)` and `(A ⧸ (x))_p ≃ A_p ⧸ (x)`.
    obtain ⟨-, -, -, hbot⟩ := hind ⊥
    let eBot : M0 ≃ₗ[A] (M0 ⧸ (⊥ : Submodule A M0)) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
    have htrans_bot :
        Module.length A (M0 ⧸ LinearMap.range (LinearMap.lsmul A M0 y)) =
          Module.length A ((M0 ⧸ (⊥ : Submodule A M0)) ⧸
            LinearMap.range (LinearMap.lsmul A (M0 ⧸ (⊥ : Submodule A M0)) y)) ∧
        Module.length A (LinearMap.ker (LinearMap.lsmul A M0 y)) =
          Module.length A (LinearMap.ker (LinearMap.lsmul A (M0 ⧸ (⊥ : Submodule A M0)) y)) := by
      constructor
      · refine LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ eBot ?_)
        ext v
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          exact ⟨eBot u, (map_smul eBot y u).symm⟩
        · rintro ⟨w, rfl⟩
          exact ⟨y • eBot.symm w, ⟨eBot.symm w, rfl⟩, by simp⟩
      · refine LinearEquiv.length_eq
          { toFun := fun u => ⟨eBot u.1, by
              change y • eBot u.1 = 0
              rw [← eBot.map_smul, show y • u.1 = 0 from u.2, map_zero]⟩
            map_add' := fun _ _ => Subtype.ext (map_add eBot _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul eBot _ _)
            invFun := fun v => ⟨eBot.symm v.1, by
              change y • eBot.symm v.1 = 0
              rw [← eBot.symm.map_smul, show y • v.1 = 0 from v.2, map_zero]⟩
            left_inv := fun _ => Subtype.ext (eBot.symm_apply_apply _)
            right_inv := fun _ => Subtype.ext (eBot.apply_symm_apply _) }
    rw [htrans_bot.1, htrans_bot.2, hbot]
    rw [finsum_eq_sum_of_support_subset _ (s := Sx) (fun p hp => by
      simp only [Function.mem_support, ne_eq] at hp
      by_contra hnot
      have hxnot : x ∉ p.1 := fun h => hnot (hfin_x.mem_toFinset.mpr h)
      exact hp (by simp [hxnot]))]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hxp : x ∈ p.1 := hfin_x.mem_toFinset.mp hp
    simp only [hxp, ↓reduceIte]
    congr 2
    -- Identify `length_{A_p} (LocalizedModule p.primeCompl (M0 ⧸ ⊥))` with `Ring.ord A_p x`.
    have : p.1.IsPrime := p.2.1
    let φ : Localization.AtPrime p.1 →ₗ[Localization.AtPrime p.1]
        LocalizedModule p.1.primeCompl (M0 ⧸ (⊥ : Submodule A M0)) :=
      IsLocalizedModule.mapExtendScalars p.1.primeCompl
        (Algebra.linearMap A (Localization.AtPrime p.1))
        (LocalizedModule.mkLinearMap p.1.primeCompl (M0 ⧸ (⊥ : Submodule A M0)))
        (Localization.AtPrime p.1) ((eBot : M0 →ₗ[A] _).comp (Ideal.Quotient.mkₐ A (Ideal.span {x})).toLinearMap)
    have hφ_mk : ∀ (r : A) (s : p.1.primeCompl),
        φ (IsLocalization.mk' (Localization.AtPrime p.1) r s) =
          LocalizedModule.mk (eBot (Ideal.Quotient.mk (Ideal.span {x}) r)) s := by
      intro r s
      have hmk : IsLocalization.mk' (Localization.AtPrime p.1) r s =
          IsLocalization.mk' (Localization.AtPrime p.1) 1 s •
            algebraMap A (Localization.AtPrime p.1) r := by
        rw [smul_eq_mul, ← IsLocalization.mk'_one (M := p.1.primeCompl) (Localization.AtPrime p.1) r,
          ← IsLocalization.mk'_mul, one_mul, mul_one]
      rw [hmk, map_smul]
      change IsLocalization.mk' (Localization.AtPrime p.1) 1 s •
          φ (Algebra.linearMap A (Localization.AtPrime p.1) r) = _
      rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply,
        LocalizedModule.mkLinearMap_apply]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        LinearEquiv.coe_coe]
      rw [show IsLocalization.mk' (Localization.AtPrime p.1) 1 s = Localization.mk 1 s from
        (congrFun (congrFun Localization.mk_eq_mk' 1) s).symm, LocalizedModule.mk_smul_mk, one_smul, mul_one]
    have hφ_surj : Function.Surjective φ := by
      intro z
      induction z using LocalizedModule.induction_on with
      | h q s =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective ⊥ q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
        exact ⟨IsLocalization.mk' (Localization.AtPrime p.1) r s, hφ_mk r s⟩
    have hφ_ker : LinearMap.ker φ = Ideal.span {algebraMap A (Localization.AtPrime p.1) x} := by
      ext z
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.1.primeCompl z
      rw [LinearMap.mem_ker, hφ_mk r s,
        show (0 : LocalizedModule p.1.primeCompl (M0 ⧸ (⊥ : Submodule A M0))) =
          LocalizedModule.mk 0 1 from (LocalizedModule.zero_mk 1).symm,
        LocalizedModule.mk_eq, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨t, ht⟩
        have ht' : t.1 • Ideal.Quotient.mk (Ideal.span {x}) r = 0 :=
          eBot.injective (by simpa [Submonoid.smul_def, map_smul, map_zero] using ht)
        change Ideal.Quotient.mk (Ideal.span {x}) t.1 *
            Ideal.Quotient.mk (Ideal.span {x}) r = 0 at ht'
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ht'
        obtain ⟨c, hc⟩ := ht'
        refine ⟨IsLocalization.mk' (Localization.AtPrime p.1) c (t * s), ?_⟩
        rw [← IsLocalization.mk'_one (M := p.1.primeCompl) (Localization.AtPrime p.1) x,
          ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_eq_iff_eq]
        simp [← hc]
        ring
      · rintro ⟨w, hw⟩
        obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.1.primeCompl w
        rw [← IsLocalization.mk'_one (M := p.1.primeCompl) (Localization.AtPrime p.1) x,
          ← IsLocalization.mk'_mul, one_mul] at hw
        obtain ⟨u, hu⟩ := IsLocalization.eq.mp hw
        refine ⟨u * t, ?_⟩
        simp only [Submonoid.smul_def, one_smul, smul_zero, ← eBot.map_smul]
        have : (u * t).1 • Ideal.Quotient.mk (Ideal.span {x}) r = 0 := by
          change Ideal.Quotient.mk (Ideal.span {x}) (u * t).1 *
              Ideal.Quotient.mk (Ideal.span {x}) r = 0
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          have h1 : (u : A) * (t : A) * r = x * ((u : A) * (s : A) * c) := by
            linear_combination hu
          exact ⟨(u : A) * (s : A) * c, h1⟩
        rw [this, map_zero]
    rw [← (LinearMap.quotKerEquivOfSurjective φ hφ_surj).length_eq, hφ_ker]
    rfl
  -- Step 4: Symmetry `herbrand b (A/(a)) = herbrand a (A/(b))`.
  have hherbrand_symm :
      ((Module.length A ((A ⧸ Ideal.span {a}) ⧸
            LinearMap.range (LinearMap.lsmul A (A ⧸ Ideal.span {a}) b))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {a}) b))).toNat : ℤ) =
      ((Module.length A ((A ⧸ Ideal.span {b}) ⧸
            LinearMap.range (LinearMap.lsmul A (A ⧸ Ideal.span {b}) a))).toNat : ℤ) -
          ((Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {b}) a))).toNat : ℤ) := by
    have hcoker_eq : ∀ x y : A,
        Module.length A ((A ⧸ Ideal.span {x}) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y)) =
          Module.length A (A ⧸ Ideal.span {x, y}) := by
      intro x y
      have hrange : LinearMap.range (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y) =
          (Ideal.span {Ideal.Quotient.mk (Ideal.span {x}) y}).restrictScalars A := by
        ext q
        constructor
        · rintro ⟨w, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
        · intro hq; obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hq; exact ⟨w, hw.symm⟩
      rw [(Submodule.quotEquivOfEq _ _ hrange).length_eq]
      have hlen_res : Module.length A ((A ⧸ Ideal.span {x}) ⧸
            (Ideal.span {Ideal.Quotient.mk (Ideal.span {x}) y}).restrictScalars A) =
          Module.length A ((A ⧸ Ideal.span {x}) ⧸
            Ideal.span {Ideal.Quotient.mk (Ideal.span {x}) y}) := rfl
      rw [hlen_res, Module.length_eq_of_surjective (R := A ⧸ Ideal.span {x}) (S := A)
        (M := (A ⧸ Ideal.span {x}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {x}) y})
        Ideal.Quotient.mk_surjective]
      exact TauCeti.ord_eq_length_quotient_span_pair x y
    have hker_eq : ∀ x y : A, y ≠ 0 →
        Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y)) =
          Module.length A (((Ideal.span {x} ⊓ Ideal.span {y} : Ideal A) : Submodule A A) ⧸
            Submodule.comap (Ideal.span {x} ⊓ Ideal.span {y} : Ideal A).subtype
              (Ideal.span {x * y} : Submodule A A)) := by
      intro x y hy
      set I : Submodule A A := (Ideal.span {x} ⊓ Ideal.span {y} : Ideal A)
      set J : Submodule A I := Submodule.comap I.subtype (Ideal.span {x * y} : Submodule A A)
      let γ : LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y) →ₗ[A] (I ⧸ J) :=
        { toFun := fun q =>
            let r := (Ideal.Quotient.mk_surjective q.1).choose
            have hr : Ideal.Quotient.mk (Ideal.span {x}) r = q.1 :=
              (Ideal.Quotient.mk_surjective q.1).choose_spec
            have hrx : y * r ∈ Ideal.span {x} := by
              have hq : Ideal.Quotient.mk (Ideal.span {x}) y *
                  Ideal.Quotient.mk (Ideal.span {x}) r = 0 := hr.symm ▸ q.2
              rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hq
              exact hq
            J.mkQ ⟨y * r, hrx, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩
          map_add' := fun q₁ q₂ => by
            set r₁ := (Ideal.Quotient.mk_surjective q₁.1).choose
            set r₂ := (Ideal.Quotient.mk_surjective q₂.1).choose
            set r₁₂ := (Ideal.Quotient.mk_surjective (q₁ + q₂).1).choose
            have hsub : r₁₂ - (r₁ + r₂) ∈ Ideal.span {x} := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
                (Ideal.Quotient.mk_surjective (q₁ + q₂).1).choose_spec,
                (Ideal.Quotient.mk_surjective q₁.1).choose_spec,
                (Ideal.Quotient.mk_surjective q₂.1).choose_spec]
              simp
            rw [← map_add]
            apply (Submodule.Quotient.eq J).mpr
            change y * r₁₂ - (y * r₁ + y * r₂) ∈ Ideal.span {x * y}
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
            linear_combination y * hc
          map_smul' := fun s q => by
            set r := (Ideal.Quotient.mk_surjective q.1).choose
            set sr := (Ideal.Quotient.mk_surjective (s • q).1).choose
            have hsub : sr - s * r ∈ Ideal.span {x} := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
                (Ideal.Quotient.mk_surjective (s • q).1).choose_spec,
                (Ideal.Quotient.mk_surjective q.1).choose_spec]
              exact sub_self _
            simp only [RingHom.id_apply]
            rw [← map_smul]
            apply (Submodule.Quotient.eq J).mpr
            change y * sr - s * (y * r) ∈ Ideal.span {x * y}
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
            linear_combination y * hc }
      have hγ_bij : Function.Bijective γ := by
        constructor
        · intro q₁ q₂ hq
          set r₁ := (Ideal.Quotient.mk_surjective q₁.1).choose
          set r₂ := (Ideal.Quotient.mk_surjective q₂.1).choose
          have hmem : y * r₁ - y * r₂ ∈ Ideal.span {x * y} :=
            (Submodule.Quotient.eq J).mp hq
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
          have hr : r₁ - r₂ = x * c := mul_left_cancel₀ hy (by linear_combination hc)
          apply Subtype.ext
          rw [← (Ideal.Quotient.mk_surjective q₁.1).choose_spec,
            ← (Ideal.Quotient.mk_surjective q₂.1).choose_spec,
            Ideal.Quotient.eq]
          exact Ideal.mem_span_singleton.mpr ⟨c, hr⟩
        · intro z
          obtain ⟨⟨w, hwx, hwy⟩, rfl⟩ := Submodule.Quotient.mk_surjective J z
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hwy
          have hq : Ideal.Quotient.mk (Ideal.span {x}) r ∈
              LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {x}) y) := by
            change Ideal.Quotient.mk (Ideal.span {x}) y *
                Ideal.Quotient.mk (Ideal.span {x}) r = 0
            rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
            exact hwx
          refine ⟨⟨Ideal.Quotient.mk (Ideal.span {x}) r, hq⟩, ?_⟩
          set r' := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {x}) r)).choose
          have hsub : r' - r ∈ Ideal.span {x} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
              (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {x}) r)).choose_spec,
              sub_self]
          apply (Submodule.Quotient.eq J).mpr
          change y * r' - y * r ∈ Ideal.span {x * y}
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
          refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
          linear_combination y * hc
      exact (LinearEquiv.ofBijective γ hγ_bij).length_eq
    rw [hcoker_eq a b, hcoker_eq b a, Set.pair_comm a b, hker_eq a b hb, hker_eq b a ha]
    have hinf : (Ideal.span {a} ⊓ Ideal.span {b} : Ideal A) = Ideal.span {b} ⊓ Ideal.span {a} :=
      inf_comm _ _
    have hmul : (Ideal.span {a * b} : Ideal A) = Ideal.span {b * a} := by rw [mul_comm]
    congr 3
    refine LinearEquiv.length_eq
      (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hinf) ?_)
    ext z
    simp [hmul]
  -- Step 5: Match each height-one prime term of `tameSymbolSum A a b` with the difference of sums.
  set fa : (FractionRing A)ˣ :=
    Units.mk0 (algebraMap A (FractionRing A) a)
      ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr ha)
  set fb : (FractionRing A)ˣ :=
    Units.mk0 (algebraMap A (FractionRing A) b)
      ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hb)
  have hterm : ∀ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
      haveI : p.1.IsPrime := p.2.1
      haveI : IsNoetherianRing (A ⧸ p.1) :=
        isNoetherianRing_of_surjective A (A ⧸ p.1) (Ideal.Quotient.mk p.1)
          Ideal.Quotient.mk_surjective
      haveI : Ring.KrullDimLE 1 (A ⧸ p.1) :=
        krullDimLE_one_quotient_of_height_eq_one A p.1 p.2.2
      tameSymbolTerm A p.1 p.2.2 fa fb =
        (if a ∈ p.1 then
          ((Ring.ord (Localization.AtPrime p.1) (algebraMap A _ a)).toNat : ℤ) *
            ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 b)).toNat : ℤ)
        else 0) -
        (if b ∈ p.1 then
          ((Ring.ord (Localization.AtPrime p.1) (algebraMap A _ b)).toNat : ℤ) *
            ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ)
        else 0) := by
    intro p
    have : p.1.IsPrime := p.2.1
    let : Algebra (Localization.AtPrime p.1) (FractionRing A) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p.1) (FractionRing A)
        p.1.primeCompl (nonZeroDivisors A) p.1.primeCompl_le_nonZeroDivisors
    have : IsScalarTower A (Localization.AtPrime p.1) (FractionRing A) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p.1)
        (FractionRing A) p.1.primeCompl (nonZeroDivisors A) p.1.primeCompl_le_nonZeroDivisors
    have : IsFractionRing (Localization.AtPrime p.1) (FractionRing A) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.1.primeCompl _ _
    have : IsDiscreteValuationRing (Localization.AtPrime p.1) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p.2.2 _
    have : IsNoetherianRing (A ⧸ p.1) :=
      isNoetherianRing_of_surjective A (A ⧸ p.1) (Ideal.Quotient.mk p.1) Ideal.Quotient.mk_surjective
    have : Ring.KrullDimLE 1 (A ⧸ p.1) := krullDimLE_one_quotient_of_height_eq_one A p.1 p.2.2
    have hlog_eq : ∀ x : A, x ≠ 0 →
        WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (algebraMap A (FractionRing A) x)) =
          ((Ring.ord (Localization.AtPrime p.1) (algebraMap A _ x)).toNat : ℤ) := by
      intro x hx
      have hx' : algebraMap A (Localization.AtPrime p.1) x ≠ 0 := by
        intro h0
        apply hx
        exact IsFractionRing.injective A (FractionRing A) (by
          rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A), h0,
            map_zero, map_zero])
      have hnz := mem_nonZeroDivisors_of_ne_zero hx'
      rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A),
        Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe _ hnz
          (ENat.natCast_toNat (Ring.ord_ne_top hnz)).symm]
      exact WithZero.log_exp _
    have hord_quot_eq : ∀ x : A, x ∉ p.1 →
        WithZero.log (Ring.ordFrac (A ⧸ p.1) (K := p.1.ResidueField)
          (algebraMap (A ⧸ p.1) p.1.ResidueField (Ideal.Quotient.mk p.1 x))) =
        ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 x)).toNat : ℤ) := by
      intro x hx
      have hx' : Ideal.Quotient.mk p.1 x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have hnz := mem_nonZeroDivisors_of_ne_zero hx'
      rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe _ hnz
        (ENat.natCast_toNat (Ring.ord_ne_top hnz)).symm]
      exact WithZero.log_exp _
    by_cases hap : a ∈ p.1
    · have hbp : b ∉ p.1 := (hcop p.1 p.2.1 p.2.2).resolve_left (not_not.mpr hap)
      simp only [hap, hbp, ↓reduceIte, sub_zero]
      have hbu : IsUnit (algebraMap A (Localization.AtPrime p.1) b) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 b).mpr hbp
      have hbo : Ring.ordFrac (Localization.AtPrime p.1) (fb : FractionRing A) = 1 := by
        change Ring.ordFrac (Localization.AtPrime p.1) (algebraMap A (FractionRing A) b) = 1
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
        exact Ring.ordFrac_of_isUnit hbu
      set e := (Ring.ord (Localization.AtPrime p.1) (algebraMap A _ a)).toNat
      have hao : WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fa : FractionRing A)) = e :=
        hlog_eq a ha
      set u : (Localization.AtPrime p.1)ˣ := hbu.unit ^ e
      have hu : algebraMap (Localization.AtPrime p.1) (FractionRing A) u =
          (fb : FractionRing A) ^
            WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fa : FractionRing A)) /
          (fa : FractionRing A) ^
            WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fb : FractionRing A)) := by
        rw [hbo, WithZero.log_one, zpow_zero, div_one, hao, zpow_natCast]
        change algebraMap (Localization.AtPrime p.1) (FractionRing A)
          (algebraMap A (Localization.AtPrime p.1) b ^ e) = (algebraMap A (FractionRing A) b) ^ e
        rw [map_pow, ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
      rw [tameSymbolTerm_eq_of_eq A p.1 p.2.2 fa fb u hu]
      have hres : IsLocalRing.residue (Localization.AtPrime p.1) u.val =
          (algebraMap (A ⧸ p.1) p.1.ResidueField (Ideal.Quotient.mk p.1 b)) ^ e := by
        change IsLocalRing.residue (Localization.AtPrime p.1)
            (algebraMap A (Localization.AtPrime p.1) b ^ e) = _
        rw [map_pow, Ideal.algebraMap_quotient_residueField_mk]
        rfl
      rw [hres, map_pow, WithZero.log_pow, hord_quot_eq b hbp, nsmul_eq_mul]
    · by_cases hbp : b ∈ p.1
      · simp only [hap, hbp, ↓reduceIte, zero_sub]
        have hau : IsUnit (algebraMap A (Localization.AtPrime p.1) a) :=
          (IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 a).mpr hap
        have hao : Ring.ordFrac (Localization.AtPrime p.1) (fa : FractionRing A) = 1 := by
          change Ring.ordFrac (Localization.AtPrime p.1) (algebraMap A (FractionRing A) a) = 1
          rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
          exact Ring.ordFrac_of_isUnit hau
        set d := (Ring.ord (Localization.AtPrime p.1) (algebraMap A _ b)).toNat
        have hbo : WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fb : FractionRing A)) = d :=
          hlog_eq b hb
        set u : (Localization.AtPrime p.1)ˣ := (hau.unit ^ d)⁻¹
        have hu : algebraMap (Localization.AtPrime p.1) (FractionRing A) u =
            (fb : FractionRing A) ^
              WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fa : FractionRing A)) /
            (fa : FractionRing A) ^
              WithZero.log (Ring.ordFrac (Localization.AtPrime p.1) (fb : FractionRing A)) := by
          rw [hao, WithZero.log_one, zpow_zero, hbo, zpow_natCast, one_div]
          rw [show algebraMap (Localization.AtPrime p.1) (FractionRing A) u =
              (algebraMap (Localization.AtPrime p.1) (FractionRing A) (hau.unit ^ d : (Localization.AtPrime p.1)ˣ))⁻¹ from
            map_units_inv (algebraMap (Localization.AtPrime p.1) (FractionRing A)).toMonoidHom (hau.unit ^ d)]
          congr 1
          change algebraMap (Localization.AtPrime p.1) (FractionRing A)
            (algebraMap A (Localization.AtPrime p.1) a ^ d) = (algebraMap A (FractionRing A) a) ^ d
          rw [map_pow, ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
        rw [tameSymbolTerm_eq_of_eq A p.1 p.2.2 fa fb u hu]
        have hres : IsLocalRing.residue (Localization.AtPrime p.1) u.val =
            ((algebraMap (A ⧸ p.1) p.1.ResidueField (Ideal.Quotient.mk p.1 a)) ^ d)⁻¹ := by
          rw [show IsLocalRing.residue (Localization.AtPrime p.1) u.val =
              (IsLocalRing.residue (Localization.AtPrime p.1) (hau.unit ^ d : (Localization.AtPrime p.1)ˣ).val)⁻¹ from
            map_units_inv (IsLocalRing.residue (Localization.AtPrime p.1)).toMonoidHom (hau.unit ^ d)]
          congr 1
        rw [hres, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow, hord_quot_eq a hap,
          nsmul_eq_mul]
      · simp only [hap, hbp, ↓reduceIte, sub_self]
        have hao : Ring.ordFrac (Localization.AtPrime p.1) (fa : FractionRing A) = 1 := by
          change Ring.ordFrac (Localization.AtPrime p.1) (algebraMap A (FractionRing A) a) = 1
          rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
          exact Ring.ordFrac_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 a).mpr hap)
        have hbo : Ring.ordFrac (Localization.AtPrime p.1) (fb : FractionRing A) = 1 := by
          change Ring.ordFrac (Localization.AtPrime p.1) (algebraMap A (FractionRing A) b) = 1
          rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A)]
          exact Ring.ordFrac_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 b).mpr hbp)
        rw [tameSymbolTerm_eq_of_eq A p.1 p.2.2 fa fb 1 (by simp [hao, hbo])]
        simp
  -- Finite support for the two halves.
  have hfin_half : ∀ x y : A, x ≠ 0 →
      Function.HasFiniteSupport fun p : {p : Ideal A // p.IsPrime ∧ p.height = 1} =>
        haveI : p.1.IsPrime := p.2.1
        if x ∈ p.1 then
          ((Ring.ord (Localization.AtPrime p.1) (algebraMap A _ x)).toNat : ℤ) *
            ((Ring.ord (A ⧸ p.1) (Ideal.Quotient.mk p.1 y)).toNat : ℤ)
        else 0 := by
    intro x y hx
    refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A) (Ideal.span {x})).preimage
      (Subtype.val_injective.injOn)).subset fun p hp => ?_
    have hxp : x ∈ p.1 := by
      by_contra hnot
      exact hp (by simp [hnot])
    refine ⟨⟨p.2.1, (Ideal.span_singleton_le_iff_mem _).mpr hxp⟩, fun q ⟨hqP, hxq⟩ hqp => ?_⟩
    by_contra hlt
    have hqlt : q < p.1 := lt_of_le_of_ne hqp (fun heq => hlt (heq ▸ le_rfl))
    have hqbot : q ≠ ⊥ := fun h0 =>
      hx (Ideal.mem_bot.mp (h0 ▸ (Ideal.span_singleton_le_iff_mem _).mp hxq))
    have h3 : (2 : ℕ∞) ≤ p.1.height := by
      have : p.1.IsPrime := p.2.1
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact bot_le
        _ ≤ q.height + 1 := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hqbot)
        _ ≤ p.1.height := Ideal.height_add_one_le_of_lt_of_isPrime hqlt
    rw [p.2.2] at h3
    exact absurd h3 (by decide)
  rw [tameSymbolSum_eq_subtype]
  rw [finsum_congr hterm, finsum_sub_distrib (hfin_half a b ha) (hfin_half b a hb),
    ← hherbrand_eval a b ha hb hcop,
    ← hherbrand_eval b a hb ha (fun p hp hp1 => (hcop p hp hp1).symm),
    hherbrand_symm, sub_self]

end Properties

end HodgeAtoms.Chow.FirstChernCapCommute

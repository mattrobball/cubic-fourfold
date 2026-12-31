module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.center_substitution_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.of_exp_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp

public section

open scoped Classical BigOperators MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- The exponential of a finite sum of divisor coordinates, with its complex constant term split
off, sends zero to one and sums of curve classes to products. -/
theorem novikovDivisorCharacter_exp {σ M K Δ : Type*}
    [AddCommMonoid M] [Field K] [Algebra ℂ K] [CharZero K] [AddCommMonoid Δ]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (m : ℕ)
    (s : Fin m → MvPowerSeries σ (TauCeti.NovikovSeries K M energy))
    (c : Fin m → ℂ)
    (hc : ∀ i, (MvPowerSeries.coeff (0 : σ →₀ ℕ) (s i)).coeff 0 = algebraMap ℂ K (c i))
    (p : Fin m → Δ →+ ℂ) :
    let B := TauCeti.NovikovSeries K M energy
    let a (δ : Δ) : MvPowerSeries σ B :=
      ∑ i, s i * MvPowerSeries.C (algebraMap ℂ B (p i δ))
    let a₀ (δ : Δ) : ℂ := ∑ i, c i * p i δ
    let χ (δ : Δ) : MvPowerSeries σ B :=
      MvPowerSeries.C (algebraMap ℂ B (Complex.exp (a₀ δ))) *
        NormedSpace.exp (a δ - MvPowerSeries.C (algebraMap ℂ B (a₀ δ)))
    χ 0 = 1 ∧ ∀ δ δ', χ (δ + δ') = χ δ * χ δ' :=
  have h := (novikovFormalExp_spec (σ := σ) (K := K) energy positive).2
  (divisorCharacterOfExpLaws energy positive m s c hc p NormedSpace.exp h.1 h.2).2

/-- The substitution homomorphism of a center with its divisor character: a coefficient ring whose
curve coefficients are polynomials maps to power series over the Laurent Novikov ring, by pushing
curve classes forward, substituting the coordinates `x`, and weighting each class by the
exponential of the divisor coordinates `s`. -/
theorem centerSubstitutionHom_character
    {MZ MY IZ σt : Type*} [AddCommMonoid MZ] [AddCommMonoid MY] [Fintype σt]
    (energyZ : MZ →+ ℝ) (energyY : MY →+ ℝ)
    (hposY : ∀ β : MY, β ≠ 0 → 0 < energyY β)
    (hfinY : ∀ E : ℝ, {β : MY | energyY β ≤ E}.Finite)
    (pushZ : MZ →+ MY)
    (hfib : ∀ β : MY, {δ : MZ | pushZ δ = β}.Finite)
    (ρ : MZ →+ ℤ) (step : ℤ)
    (CZ : Subring (TauCeti.NovikovSeries (MvPowerSeries IZ ℂ) MZ energyZ))
    (hCZ : ∀ f ∈ CZ, ∀ δ : MZ, f.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial IZ ℂ →+* MvPowerSeries IZ ℂ).range)
    (xVal : IZ → MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (m : ℕ) (s : Fin m → MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (c : Fin m → ℂ)
    (hc : ∀ i, (MvPowerSeries.coeff (0 : σt →₀ ℕ) (s i)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (c i))
    (pairing : Fin m → MZ →+ ℂ) :
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σt B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∃ ψ : ↥CZ →+* S,
      ∀ (f : ↥CZ) (p : MZ → MvPolynomial IZ ℂ),
        (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
        ∀ (J : σt →₀ ℕ) (βY : MY),
        let a (δ : MZ) : S :=
          ∑ k : Fin m, s k *
            MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (pairing k δ))
        let a₀ (δ : MZ) : ℂ := ∑ k : Fin m, c k * pairing k δ
        let χ (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (Complex.exp (a₀ δ))) *
            NormedSpace.exp (a δ - MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (a₀ δ)))
        let term (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ δ)
            (HahnSeries.single (step * ρ δ) (1 : ℂ))) *
            MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
              xVal (p δ) * χ δ
        {δ : MZ | (MvPowerSeries.coeff J (term δ)).coeff βY ≠ 0}.Finite ∧
          (MvPowerSeries.coeff J (ψ f)).coeff βY =
            ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (term δ)).coeff βY := by
  intro K B S
  let : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  let : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
  let : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  let : CommRing B := TauCeti.NovikovSeries.instCommRing
  let : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
  let : CommRing S := MvPowerSeries.instCommRing
  exact centerSubstitutionHom energyZ energyY hposY hfinY pushZ hfib ρ step CZ hCZ xVal _
    (novikovDivisorCharacter_exp (K := K) energyY hposY m s c hc pairing)

end HodgeAtoms

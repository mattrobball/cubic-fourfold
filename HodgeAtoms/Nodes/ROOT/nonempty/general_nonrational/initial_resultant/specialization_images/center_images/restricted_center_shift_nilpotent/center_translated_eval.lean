module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_map_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms

/-- Evaluation of a translated Euler coefficient map at the joint constant term of a polynomial
lift: if the coefficient at curve class zero of `f` is the power series of `P`, then
`ev (ψ f)` equals `P` evaluated at the constant terms `x` of the bulk coordinates. -/
theorem translatedMapOrigin_of_poly_lift
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ)
    {R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    (push : M →+ MY) (hpush : ∀ δ, push δ = 0 → δ = 0)
    (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (constant : J → ℂ)
    (ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hψ : IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ)
    (f : R) (p : M → MvPolynomial U ℂ)
    (hp : ∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ)
    (P : MvPolynomial U ℂ) (hp0 : p 0 = P)
    (ev : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) →+*
      LaurentSeries ℂ)
    (hev : ∀ g, ev g = (MvPowerSeries.coeff 0 g).coeff 0)
    (x : U → LaurentSeries ℂ) (hbulk : ∀ u, ev (bulk u) = x u) :
    ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ)) x P := by
  have htr := translatedMapOrigin (ω := ω) (ωY := ωY) (R := R) (push := push)
    (hpush := hpush) (exponent := exponent) (pairing := pairing)
    (bulk := bulk) (divisor := divisor) (constant := constant) (ψ := ψ) (hψ := hψ)
    (f := f) (p := p) (hp := hp) (ev := ev) (hev := hev)
  have hx : (fun u => ev (bulk u)) = x := funext hbulk
  rw [hx, hp0] at htr
  exact htr

end HodgeAtoms

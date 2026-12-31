module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map

public section

open scoped BigOperators MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- PIECE 1b -/
theorem IsTranslatedEulerCoefficientMap.exists_injective_congr
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    {ω : M →+ ℝ} {ωY : MY →+ ℝ}
    {R R' : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    {push : M →+ MY} {ex : M →+ ℤ} {pairing : J → M →+ ℂ}
    {bulk bulk' : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {c : J → ℂ} {ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    (h : IsTranslatedEulerCoefficientMap ω ωY R push ex pairing bulk divisor c ψ)
    (hi : Function.Injective ψ) (hRR : R = R') (hb : ∀ v, bulk v = bulk' v) :
    ∃ ψ' : R' →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY),
      Function.Injective ψ' ∧
        IsTranslatedEulerCoefficientMap ω ωY R' push ex pairing bulk' divisor c ψ' := by
  subst hRR
  obtain rfl : bulk = bulk' := funext hb
  exact ⟨ψ, hi, h⟩

/-- PIECE 2 -/
theorem exists_translatedFamily_of_formula
    {M MY U J σ κ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ) (hpos : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (R R' : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)) (hRR : R = R')
    (hR : ∀ f ∈ R, ∀ δ, f.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial U ℂ →+* MvPowerSeries U ℂ).range)
    (push : M →+ MY) (q : ℕ) (ρ : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk bulk' : κ → U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hbulk : ∀ j, bulk' j = bulk j)
    (divisor : κ → J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (c : κ → J → ℂ)
    (origin : ∀ j k, (MvPowerSeries.coeff (0 : σ →₀ ℕ) (divisor j k)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (c j k))
    (ψ : κ → R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hψ : ∀ (j : κ) (f : R) (p : M → MvPolynomial U ℂ),
      (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
      ∀ (J' : σ →₀ ℕ) (β : MY),
      let cB :=
        (algebraMap (LaurentSeries ℂ) (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)).comp (algebraMap ℂ (LaurentSeries ℂ))
      let S := MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)
      let a (δ : M) : S := ∑ k : J, divisor j k *
        MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) (cB (pairing k δ))
      let a₀ (δ : M) : ℂ := ∑ k : J, c j k * pairing k δ
      let rem (δ : M) : S := a δ - MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) (cB (a₀ δ))
      let χ (δ : M) : S :=
        MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) (cB (Complex.exp (a₀ δ))) *
          NormedSpace.exp (rem δ)
      let term (δ : M) : S :=
        MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single ((q : ℤ) * ρ δ) (1 : ℂ))) *
          MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)).comp (cB))
            (bulk j) (p δ) * χ δ
      {δ : M | (MvPowerSeries.coeff J' (term δ)).coeff β ≠ 0}.Finite ∧
        (MvPowerSeries.coeff J' (ψ j f)).coeff β =
          ∑ᶠ δ : M, (MvPowerSeries.coeff J' (term δ)).coeff β) :
    ∃ ψ' : κ → R' →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY),
      ∀ j, IsTranslatedEulerCoefficientMap ω ωY R' push (q • ρ) pairing
        (bulk' j) (divisor j) (c j) (ψ' j) := by
  subst hRR
  obtain rfl : bulk' = bulk := funext hbulk
  have ho : ∀ j k, (MvPowerSeries.constantCoeff (divisor j k)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (c j k) := by
    intro j k
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact origin j k
  refine ⟨ψ, fun j => ⟨fun f δ => hR f.1 f.2 δ, ho j,
    translatedDivisorExpSummable ωY hpos pairing (divisor j) (c j) (ho j), ?_⟩⟩
  intro coeffB f p hp J' β
  have h := hψ j f p hp J' β
  simp only [← nsmul_eq_mul, ← AddMonoidHom.nsmul_apply] at h
  exact h

end HodgeAtoms

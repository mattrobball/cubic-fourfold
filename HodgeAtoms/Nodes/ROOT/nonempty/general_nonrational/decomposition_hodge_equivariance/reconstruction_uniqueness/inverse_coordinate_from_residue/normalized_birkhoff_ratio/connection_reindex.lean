module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_reindex_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.bulk_star_family_map_domain

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- The quantum connection in coefficients may be computed with more bulk variables: if the point and
the section involve only the variables in the image of an increasing map `ι`, the bulk and divisor
directions agree with those computed in the smaller set of variables. -/
theorem connection_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [LinearOrder K] [LinearOrder J]
    (ι : K ↪ J) (hι : StrictMono ι) (theta : K → ℤ) (theta' : J → ℤ)
    (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (v : L → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ' : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτ : ∀ l m, τ' l (Finsupp.mapDomain ι m) = τ l m)
    (hτ0 : ∀ l n, (¬ ∃ m, Finsupp.mapDomain ι m = n) → τ' l n = 0)
    (hv : ∀ l m, v' l (Finsupp.mapDomain ι m) = v l m)
    (hv0 : ∀ l n, (¬ ∃ m, Finsupp.mapDomain ι m = n) → v' l n = 0)
    (l : L) (m : K →₀ ℕ) :
    (∀ a, bulkVPrime Y theta' exponent character b deg B cor τ' v' (ι a) l (Finsupp.mapDomain ι m) =
      bulkVPrime Y theta exponent character b deg B cor τ v a l m) ∧
    ∀ (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      divisorVPrime Y theta' exponent character b deg B cor η D τ' v' l (Finsupp.mapDomain ι m) =
        divisorVPrime Y theta exponent character b deg B cor η D τ v l m := by
  refine ⟨fun a => ?_, fun η D => ?_⟩
  · by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [bulkVPrime_of_repeated Y theta' exponent character b deg B cor τ' v' (ι a) l
            (Finsupp.mapDomain ι m) ((repeated_odd_mapDomain ι theta theta' hθ m).mpr hrep),
        bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a l m hrep]
    · rw [bulkVPrime_of_not_repeated Y theta' exponent character b deg B cor τ' v' (ι a) l
            (Finsupp.mapDomain ι m) (fun h => hrep ((repeated_odd_mapDomain ι theta theta' hθ m).mp h)),
        bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v a l m hrep]
      congr 1
      · refine Polynomial.ext fun k => ?_
        cases k with
        | zero => rw [bulkDerivV1_coeff_zero, bulkDerivV1_coeff_zero]
        | succ k =>
          rw [bulkDerivV1_coeff_succ, bulkDerivV1_coeff_succ,
            fourierLeftBulkCoefficient_mapDomain ι hι theta theta' hθ a m,
            show Finsupp.mapDomain ι m + Finsupp.single (ι a) 1 =
              Finsupp.mapDomain ι (m + Finsupp.single a 1) from by
                rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single],
            hv]
      · rw [bulkStarTauV_eq_bulkStarFamily Y theta' exponent character b deg B cor τ' v'
            (ι a) l (Finsupp.mapDomain ι m),
          bulkStarTauV_eq_bulkStarFamily Y theta exponent character b deg B cor τ v a l m]
        exact bulkStarFamily_mapDomain Y ι hι theta theta' hθ exponent character b deg B cor hIn
          τ v τ' v' hτ hτ0 hv hv0 (theta a) (theta' (ι a)) (hθ a)
          (fun l' μ => ((fourierLeftBulkCoefficient theta a μ : ℤ) : ℂ) •
            τ l' (μ + Finsupp.single a 1))
          (fun l' μ => ((fourierLeftBulkCoefficient theta' (ι a) μ : ℤ) : ℂ) •
            τ' l' (μ + Finsupp.single (ι a) 1))
          (fun l' μ => by
            show ((fourierLeftBulkCoefficient theta' (ι a) (Finsupp.mapDomain ι μ) : ℤ) : ℂ) •
                τ' l' (Finsupp.mapDomain ι μ + Finsupp.single (ι a) 1) =
              ((fourierLeftBulkCoefficient theta a μ : ℤ) : ℂ) • τ l' (μ + Finsupp.single a 1)
            rw [fourierLeftBulkCoefficient_mapDomain ι hι theta theta' hθ a μ,
              show Finsupp.mapDomain ι μ + Finsupp.single (ι a) 1 =
                Finsupp.mapDomain ι (μ + Finsupp.single a 1) from by
                  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single],
              hτ])
          (fun l' n hn => by
            show ((fourierLeftBulkCoefficient theta' (ι a) n : ℤ) : ℂ) •
                τ' l' (n + Finsupp.single (ι a) 1) = 0
            have h1 : ¬ ∃ mm, Finsupp.mapDomain ι mm = n + Finsupp.single (ι a) 1 := by
              rintro ⟨mm, hmm⟩
              apply hn
              refine ⟨mm - Finsupp.single a 1, ?_⟩
              rw [Finsupp.mapDomain_tsub ι.injective, Finsupp.mapDomain_single, hmm,
                add_tsub_cancel_right]
            rw [hτ0 l' _ h1, smul_zero])
          l m
  · by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [divisorVPrime_of_repeated Y theta' exponent character b deg B cor η D τ' v' l
            (Finsupp.mapDomain ι m) ((repeated_odd_mapDomain ι theta theta' hθ m).mpr hrep),
        divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hrep]
    · rw [divisorVPrime_of_not_repeated Y theta' exponent character b deg B cor η D τ' v' l
            (Finsupp.mapDomain ι m)
            (fun h => hrep ((repeated_odd_mapDomain ι theta theta' hθ m).mp h)),
        divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep]
      congr 1
      · rw [hv l m]
      · refine bulkStarFamily_mapDomain Y ι hι theta theta' hθ exponent character b deg B cor hIn
          τ v τ' v' hτ hτ0 hv hv0 (0 : ℤ) (0 : ℤ) Iff.rfl
          (divisorLetterFamily η D τ) (divisorLetterFamily η D τ')
          (fun l' μ => by
            rw [divisorLetterFamily_def, divisorLetterFamily_def, hτ]
            have h0 : ((l', Finsupp.mapDomain ι μ) = 0) ↔ ((l', μ) = 0) := by
              constructor
              · intro h
                obtain ⟨rfl, hμ⟩ := Prod.mk.inj h
                exact Prod.ext rfl (Finsupp.mapDomain_injective ι.injective
                  (hμ.trans Finsupp.mapDomain_zero.symm))
              · intro h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact Prod.ext rfl (by simp)
            by_cases hμ : (l', μ) = 0
            · rw [if_pos (h0.mpr hμ), if_pos hμ]
            · rw [if_neg (fun h => hμ (h0.mp h)), if_neg hμ])
          (fun l' n hn => by
            rw [divisorLetterFamily_def, hτ0 l' n hn, smul_zero]
            by_cases h0 : (l', n) = 0
            · exfalso
              apply hn
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
              exact ⟨0, Finsupp.mapDomain_zero⟩
            · rw [if_neg h0, add_zero])
          l m

end HodgeAtoms

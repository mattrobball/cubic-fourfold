module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_basis_independent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_star_group
public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Group a divisor star by its polynomial input, allowing finite admissible
triples even when the input is supported outside the background cone. -/
@[blueprint "HodgeAtoms.sliceDivisor_star_group"]
theorem sliceDivisor_star_group
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hfin : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite)
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (l : L) (m : J →₀ ℕ) (k : ℕ)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {I : Type} [Fintype I]
    (β : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    let unit (i : I) (x : L) (u : J →₀ ℕ) :=
      if x = 0 ∧ u = 0 then Polynomial.C (β i) else 0
    let term (s : L × (J →₀ ℕ)) := if s.2 ≤ m then
      ((-1 : ℂ) ^ bulkCrossExp theta s.2 (m - s.2)) •
        ∑ i, β.repr ((v s.1 s.2).coeff k) i •
          (bulkStarFamily Y theta exponent character b deg B cor τ 0 (divisorLetterFamily η D τ) (unit i)
            (l - s.1) (m - s.2)).coeff 0 else 0
    Function.HasFiniteSupport term ∧
      (bulkStarFamily Y theta exponent character b deg B cor τ 0 (divisorLetterFamily η D τ) v l m).coeff k =
        ∑ᶠ s, term s := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Cc := effectiveNumericalCurveClasses Y.structureMap
  have hle_of_eq : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
      (exponent d, 0) + ψ + φ + Λ.sum = (l, m) → ψ.2 ≤ m := by
    intro d ψ φ Λ h
    have h2f : ψ.2 + (φ + Λ.sum).2 = m := by
      have h' := congrArg (fun z : (L × (J →₀ ℕ)) => z.2) h
      simpa only [Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add, add_assoc] using h'
    rw [Finsupp.le_iff]
    intro j hj
    have h2 := congrArg (fun f : J →₀ ℕ => f j) h2f
    simp only [Finsupp.add_apply] at h2
    omega
  let ζdiv : L → (J →₀ ℕ) → H := divisorLetterFamily η D τ
  let back1 : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := fun s =>
    match s.2.2 with
    | [] => (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), [])
    | y :: ys => (s.1, s.2.1, y, ys)
  let Tdiv : Finset (Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))) :=
    ((((hfin l m).toFinset.image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) =>
        (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), s.2.2))) ∪
      ((hfin l m).toFinset.filter (fun s => s.2.2 ≠ [])).image back1)).filter
        (fun q => q.2.1.2 ≤ m ∧ v q.2.1.1 q.2.1.2 ≠ 0)
  have hTle_div : ∀ q ∈ Tdiv, q.2.1.2 ≤ m := fun q hq =>
    (Finset.mem_filter.mp hq).2.1
  have hTv_div : ∀ q ∈ Tdiv, v q.2.1.1 q.2.1.2 ≠ 0 := fun q hq =>
    (Finset.mem_filter.mp hq).2.2
  have hT_div : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
      v ψ.1 ψ.2 ≠ 0 → ζdiv φ.1 φ.2 ≠ 0 →
      (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
      (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
      (d, ψ, φ, Λ) ∈ Tdiv := by
    intro d ψ φ Λ hv hζ hτ heq
    have hleψ : ψ.2 ≤ m := hle_of_eq d ψ φ Λ heq
    have hmem_union : (d, ψ, φ, Λ) ∈
        ((hfin l m).toFinset.image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) =>
          (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), s.2.2))) ∪
        ((hfin l m).toFinset.filter (fun s => s.2.2 ≠ [])).image back1 := by
      by_cases hφ0 : φ = 0
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_image.mpr ⟨(d, ψ, Λ), ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          refine ⟨hv, hτ, ?_⟩
          simpa [hφ0] using heq
        · rw [hφ0]
      · refine Finset.mem_union.mpr (Or.inr ?_)
        have hφτ : τ φ.1 φ.2 ≠ 0 := by
          intro h0
          apply hζ
          dsimp only [ζdiv]
          rw [divisorLetterFamily_def, h0, smul_zero, if_neg hφ0, zero_add]
        have hmem : (d, ψ, φ :: Λ) ∈
            (hfin l m).toFinset.filter (fun s => s.2.2 ≠ []) := by
          refine Finset.mem_filter.mpr ⟨?_, List.cons_ne_nil _ _⟩
          rw [Set.Finite.mem_toFinset]
          refine ⟨hv, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hφτ
            · exact hτ y hy
          · simpa [List.sum_cons, add_assoc] using heq
        refine Finset.mem_image.mpr ⟨(d, ψ, φ :: Λ), hmem, ?_⟩
        dsimp only [back1]
    exact Finset.mem_filter.mpr ⟨hmem_union, hleψ, hv⟩
  have hsign_div_gen : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x),
      ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N₁ →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
        b₁.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta 0 d₁ ψ φ Λ P =
        bulkStarSignIn theta ψ φ Λ * (fun _ : J →₀ ℕ => (1 : ℂ)) ψ.2 := by
    intro N₁ b₁ d₁ hb₁ ψ φ Λ P hlen hz
    rw [bulkStarFamilySign_of_even theta 0 (by simp) d₁ ψ φ Λ P]
    simp
  have hsign_d := hsign_div_gen N b deg hb
  have hg := slice_star_group Y theta exponent character B cor hIn τ v ζdiv
    0 (fun _ => 1) rfl b deg l m k hsign_d Tdiv hTle_div hTv_div hT_div β
  simpa only [mul_one, ζdiv] using hg
end HodgeAtoms

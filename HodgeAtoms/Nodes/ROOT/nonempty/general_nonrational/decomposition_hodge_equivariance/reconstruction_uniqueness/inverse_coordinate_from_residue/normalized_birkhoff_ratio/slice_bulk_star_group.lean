module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_basis_independent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_star_group
public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Separate the input polynomial of a bulk star product from the action on
constant columns, assuming finiteness only of admissible triples. -/
theorem sliceBulk_star_group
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
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hfin : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite)
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (l : L) (m : J →₀ ℕ) (k : ℕ)
    (a : J)
    {I : Type} [Fintype I]
    (β : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    let unit (i : I) (x : L) (u : J →₀ ℕ) :=
      if x = 0 ∧ u = 0 then Polynomial.C (β i) else 0
    let term (s : L × (J →₀ ℕ)) := if s.2 ≤ m then
      ((-1 : ℂ) ^ bulkCrossExp theta s.2 (m - s.2) * (bulkDerivSign theta a s.2 : ℂ)) •
        ∑ i, β.repr ((v s.1 s.2).coeff k) i •
          (bulkStarTauV Y theta exponent character b deg B cor τ (unit i) a
            (l - s.1) (m - s.2)).coeff 0 else 0
    Function.HasFiniteSupport term ∧
      (bulkStarTauV Y theta exponent character b deg B cor τ v a l m).coeff k =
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
  let c0 : J →₀ ℕ := Finsupp.single a 1
  let ζbulk : L → (J →₀ ℕ) → H := fun l' m' =>
    ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) • τ l' (m' + c0)
  let σb : (J →₀ ℕ) → ℂ := fun m' => (bulkDerivSign theta a m' : ℂ)
  have hsign_bulk_gen : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x),
      ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N₁ →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
        b₁.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta (theta a) d₁ ψ φ Λ P =
        bulkStarSignIn theta ψ φ Λ * σb ψ.2 := by
    intro N₁ b₁ d₁ hb₁ ψ φ Λ P hlen hz
    let ϑ₁ : Fin N₁ → ℤ := fun i => if decide (d₁ i % 2 = 1) then (1 : ℤ) else 0
    have hpar : ∀ (i : Fin N₁) (s : (L × (J →₀ ℕ))), b₁.repr (τ s.1 s.2) i ≠ 0 →
        (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ₁ i)) :=
      fun i s h => repr_parity Y theta τ hparity b₁ d₁ hb₁ i s h
    have hs := bulkDerivSign_prod_letters theta a ϑ₁
      (fun i s => b₁.repr (τ s.1 s.2) i) hpar Λ P hlen hz
    rw [bulkStarFamilySign_eq_bulkStarCoeff (theta := theta) (a := a) (deg := d₁),
      bulkStarCoeff_def]
    linear_combination
      (bulkStarSignIn theta ψ φ Λ * ((bulkDerivSign theta a ψ.2 : ℤ) : ℂ)) * hs
  let back : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := fun s =>
    match s.2.2 with
    | [] => (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), [])
    | y :: ys => (s.1, s.2.1, (y.1, y.2 - c0), ys)
  let Tbulk : Finset (Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))) :=
    (((hfin l (m + c0)).toFinset.filter (fun s => s.2.2 ≠ [])).image back).filter
      (fun q => q.2.1.2 ≤ m ∧ v q.2.1.1 q.2.1.2 ≠ 0)
  have hTle_bulk : ∀ q ∈ Tbulk, q.2.1.2 ≤ m := fun q hq =>
    (Finset.mem_filter.mp hq).2.1
  have hTv_bulk : ∀ q ∈ Tbulk, v q.2.1.1 q.2.1.2 ≠ 0 := fun q hq =>
    (Finset.mem_filter.mp hq).2.2
  have hT_bulk : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
      v ψ.1 ψ.2 ≠ 0 → ζbulk φ.1 φ.2 ≠ 0 →
      (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
      (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
      (d, ψ, φ, Λ) ∈ Tbulk := by
    intro d ψ φ Λ hv hζ hτ heq
    have hφτ : τ φ.1 (φ.2 + c0) ≠ 0 := by
      intro h0
      apply hζ
      dsimp only [ζbulk]
      rw [h0, smul_zero]
    let y0 : (L × (J →₀ ℕ)) := (φ.1, φ.2 + c0)
    let s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := (d, ψ, y0 :: Λ)
    have hsS : s ∈ (hfin l (m + c0)).toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hv, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hφτ
        · exact hτ y hy
      · show (exponent d, (0 : J →₀ ℕ)) + ψ + (y0 :: Λ).sum = (l, m + c0)
        refine Prod.ext ?_ ?_
        · have h1 := congrArg (fun z : (L × (J →₀ ℕ)) => z.1) heq
          simp only [Prod.fst_add, add_assoc] at h1
          simp only [List.sum_cons, y0, Prod.fst_add, add_assoc]
          rw [← h1]
        · ext j
          change (((exponent d, (0 : J →₀ ℕ)) + ψ + (y0 :: Λ).sum).2) j = (m + c0) j
          have h2 := congrArg (fun z : (L × (J →₀ ℕ)) => z.2 j) heq
          simp only [Prod.snd_add, Finsupp.add_apply, zero_add] at h2
          simp only [List.sum_cons, y0, Prod.snd_add, Finsupp.add_apply, zero_add]
          omega
    have hsne : s.2.2 ≠ [] := by
      dsimp only [s]
      exact List.cons_ne_nil _ _
    have hsub : (y0.1, y0.2 - c0) = φ := by
      refine Prod.ext rfl ?_
      ext j
      dsimp only [y0]
      rw [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    have hback_eq : back s = (d, ψ, φ, Λ) := by
      dsimp only [back, s]
      rw [hsub]
    have hleψ : ψ.2 ≤ m := hle_of_eq d ψ φ Λ heq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, ?_, hback_eq⟩, hleψ, hv⟩
    refine Finset.mem_filter.mpr ⟨hsS, hsne⟩

  have hσ : σb 0 = 1 := by simp [σb, bulkDerivSign_def]
  have hg := slice_star_group Y theta exponent character B cor hIn τ v ζbulk
    (theta a) σb hσ b deg l m k (hsign_bulk_gen N b deg hb) Tbulk
    hTle_bulk hTv_bulk hT_bulk β
  simpa only [bulkStarTauV_eq_bulkStarFamily, σb, ζbulk, c0] using hg
end HodgeAtoms

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public section
open TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms
open QRR
local notation "Laur" => LaurentPolynomial ℂ

/-- Move the polynomial normal Euler insertion into the occupied coordinates
and split off the free descendant selectors in the central Betti test. -/
theorem bigJFixed_central_metric (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : Polynomial (CohomologyRing F)) (he : e.toLaurent = gradedBundleEquivariantEulerClass F W V)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (u : Fin n ↪ Fin s) (k₀ t : Fin s → ℕ) (r : Fin n → ν)
    (out : Polynomial (CohomologyRing F))
    (p : Fin (s+1) → Polynomial (CohomologyRing F))
    (M : TopCat.{0}) (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)))
    (g : Fin (s+1) → CohomologyRing F →ₐ[ℂ] OrdinaryCohomologyRing M ℂ) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let free := (Finset.univ.map u)ᶜ
    let coord := fun (a : Polynomial (CohomologyRing F)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    let E := fun l j => TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l)))
    (∀ i, i ∉ Set.range u ↔ (L i).card = 1 ∧ d i = 0) →
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) →
    (∀ l, p (u l).castSucc = e * Polynomial.C (dualVectors F φ (r l))) →
    (∀ a, σ a ∈ free → p (σ a).castSucc = src (w a)) →
    p (Fin.last s) = out →
    (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) *
      bigJFixed_componentScalar M z (List.ofFn fun i => (p i).map (g i).toRingHom).prod =
    ∑ v : Fin (s+1) → ν, (∏ l, E (r l) (v (u l).castSucc)) *
      (∏ i ∈ free, bigJFixed_leg δ (fun a => coord (src a)) dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) *
      bigJFixed_componentScalar M z (List.ofFn fun i => Polynomial.C (g i (φ (v i)))).prod := by
  intro L f free coord E h hk ho hf hl
  have ee : TauCeti.toLaurentTensor ℂ _ e = equivariantEulerClass F hw V := by
    apply (TauCeti.laurentTensorCoeff ℂ _).injective
    ext l
    rw [laurentTensorCoeff_equivariantEulerClass, ← he]
    by_cases h : l < 0
    · rw [TauCeti.laurentTensorCoeff_toLaurentTensor_apply_of_neg _ h, LaurentPolynomial.coeff_toLaurent,
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i,rfl⟩
          exact (not_lt_of_ge (Int.natCast_nonneg i)) h)]
    · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      rw [TauCeti.laurentTensorCoeff_toLaurentTensor_apply_natCast, LaurentPolynomial.coeff_toLaurent_natCast]
  obtain ⟨ha,hs⟩ := bigJFixed_component_polynomial M z
  rw [bigJFixed_central_word φ p g _ ha hs]
  refine bigJFixed_central_coordinates δ (fun a => coord (src a)) dual D w k σ d t u k₀ E
    (coord out) r (fun i => coord (p i)) (fun v => bigJFixed_componentScalar M z
      (List.ofFn fun i => Polynomial.C (g i (φ (v i)))).prod) h hk ?_ ?_ ?_
  · intro l
    simp only [ho, coord, E, map_mul, ee, TauCeti.toLaurentTensor_C]
  · intro a ha
    rw [hf a ha]
  · rw [hl]
end HodgeAtoms

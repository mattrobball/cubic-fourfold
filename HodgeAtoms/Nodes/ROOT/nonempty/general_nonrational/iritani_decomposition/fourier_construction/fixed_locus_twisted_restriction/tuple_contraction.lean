module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.raw_contraction

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open QRR Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

local notation "Laur" => LaurentPolynomial ℂ

/-- Sum the ordered matching evaluations over a central class and one
component per occupied slot. The virtual dimension bounds smoothing powers
before the tuple sum is interchanged with the descendant expansion. -/
theorem bigJFixed_tuple_contraction (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {Γ ν : Type} [AddCommMonoid Γ] [Fintype ν] {N : ℕ}
    (emb : ↥(effectiveNumericalCurveClasses F.over.hom) →+ Γ) (δ : Fin N → ℕ)
    (φ : ν → CohomologyRing F) (src dual : Fin N → ν → Laur) (last : ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
    (hd : (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀)
    {n : ℕ} (u : Fin n ↪ Fin s) {A : Fin n → Type} [∀ l, Fintype (A l)]
    (P : ∀ l, A l → ℕ → ν → Laur)
    (ev : (↥(representedStableMapNumericalFiber F e) × (∀ l, A l)) → (Fin s → ℕ) → Laur) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let leg := fun i t r => bigJFixed_leg δ src dual D (L i).card
      (d i) (fun a => k (f i a)) t (fun a => w (f i a)) r
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    (∀ l t r, leg (u l) t r = ∑ a, P l a t r) →
    (∀ x t, ev x t = ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ l, P l (x.2 l) (t (u l)) (v (u l).castSucc)) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
      last (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1)
        x.1.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t j)) →
    (∑ x, ∑ᶠ t, ev x t) = ∑ᶠ t, bigJFixed_rawContraction emb δ src dual last D
      (fun m e v => eulerNormalizationTwistedCorrelator F hw V m e (fun i => φ (v i)))
      m₀ d₀ j w k s e t σ d := by
  intro L f leg inv hleg he
  let S : Laur →+ Laur := ⟨⟨fun a => ((-1 : ℂ)^inv) • a, smul_zero _⟩, smul_add _⟩
  let Z := fun (t : Fin s → ℕ) (b : ↥(representedStableMapNumericalFiber F e))
      (v : Fin (s+1) → ν) => eulerTwistedCorrelatorFixedClass F hw V (s+1)
        b.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t j)
  refine (bigJFixed_occupied_finsum u
    (fun t i (v : Fin (s+1) → ν) => leg i (t i) (v i.castSucc))
    (fun t l a v => P l a (t (u l)) (v (u l).castSucc)) (fun v => last (v (Fin.last s)))
    Z (fun t v => eulerNormalizationTwistedCorrelator F hw V (s+1) e
      (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t j))
    (fun t l v => hleg l _ _) (fun t v => bigJFixed_central_class_sum F hw V _ e _ _)
    S ev ?_ he).trans ?_
  · intro x
    refine ⟨fun _ => Finset.range ((gwVirtualDimension F (s+1) x.1.val.2).toNat + 1), ?_⟩
    intro t h i
    by_contra hn
    apply h
    rw [he]
    refine (congrArg (((-1 : ℂ)^inv) • ·) (Finset.sum_eq_zero ?_)).trans (smul_zero _)
    intro v _
    have hz : Z t x.1 v = 0 := by
      by_contra hne
      exact hn (bigJFixed_central_bound F hw V s x.1.val.2 (fun i => φ (v i)) t j hne i)
    exact mul_eq_zero_of_right _ hz
  · refine congrArg finsum (funext fun t => ?_)
    rw [bigJFixed_rawContraction_expansion]
    dsimp only
    rw [ite_eq_left hd]
    rfl

end HodgeAtoms

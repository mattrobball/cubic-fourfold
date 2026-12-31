module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_leg
import TauCeti.Algebra.BigOperators.Finprod

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open QRR Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

local notation "Laur" => LaurentPolynomial ℂ

/-- Contract an ordered tuple with only occupied smoothing exponents varying.
The unique free marking at each other slot fixes its exponent and supplies its source factor. -/
theorem bigJFixed_signed_tuple_contraction (F : SmoothProjectiveComplexVariety)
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
    (ev : (↥(representedStableMapNumericalFiber F e) × (∀ l, A l)) → (Fin n → ℕ) → Laur) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let leg := fun i t r => bigJFixed_leg δ src dual D (L i).card
      (d i) (fun a => k (f i a)) t (fun a => w (f i a)) r
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    (∀ l t r, leg (u l) t r = ∑ a, P l a t r) →
    (∀ i ∈ (Finset.univ.map u)ᶜ, d i = 0 ∧ (L i).card = 1) →
    ∃ E : (Fin n → ℕ) ↪ (Fin s → ℕ),
    (∀ p l, E p (u l) = p l) ∧
    (∀ p a, σ a ∈ (Finset.univ.map u)ᶜ → E p (σ a) = k a) ∧
    ((∀ x p, ev x p = ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ l, P l (x.2 l) (p l) (v (u l).castSucc)) *
      (∏ a ∈ Finset.univ.filter (fun a => σ a ∈ (Finset.univ.map u)ᶜ),
        src (w a) (v (σ a).castSucc)) *
      last (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1)
        x.1.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) (E p) j)) →
    (∑ x, ∑ᶠ p, ev x p) = ∑ᶠ t, bigJFixed_rawContraction emb δ src dual last D
      (fun m e v => eulerNormalizationTwistedCorrelator F hw V m e (fun i => φ (v i)))
      m₀ d₀ j w k s e t σ d) := by
  intro L f leg inv hleg hfree
  let base (i : Fin s) := if h : i ∈ (Finset.univ.map u)ᶜ then
    k (Finset.card_eq_one_iff_existsUnique.mp (hfree i h).2).exists.choose else 0
  let E : (Fin n → ℕ) ↪ (Fin s → ℕ) :=
    ⟨fun p => Function.extend u p base, fun p q hpq => by
      funext l
      exact (u.injective.extend_apply p base l).symm.trans
        ((congrFun hpq (u l)).trans (u.injective.extend_apply q base l))⟩
  have hu (p) (l) : E p (u l) = p l := u.injective.extend_apply p base l
  have hs (p) (a) (ha : σ a ∈ (Finset.univ.map u)ᶜ) : E p (σ a) = k a := by
    have hn : ¬ ∃ l, u l = σ a := by
      rintro ⟨l,hl⟩
      exact Finset.mem_compl.mp ha (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, hl⟩)
    change Function.extend u p base (σ a) = _
    rw [Function.extend_apply' _ _ _ hn]
    dsimp only [base]
    rw [dite_eq_left ha]
    have h := Finset.card_eq_one_iff_existsUnique.mp (hfree (σ a) ha).2
    exact congrArg k (h.unique h.exists.choose_spec (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  refine ⟨E, hu, hs, ?_⟩
  intro he
  let ev' := fun (x : ↥(representedStableMapNumericalFiber F e) × (∀ l, A l)) (t : Fin s → ℕ) =>
    if E (t ∘ u) = t then ev x (t ∘ u) else 0
  have hsum (x) : (∑ᶠ p, ev x p) = ∑ᶠ t, ev' x t := by
    refine Eq.trans ?_ (TauCeti.finsum_comp_eq_of_injective E.injective (ev' x) ?_)
    · refine congrArg finsum (funext fun p => ?_)
      have ep : E p ∘ u = p := funext (hu p)
      simp only [ev', ep, ite_true]
    · intro t ht
      exact ite_eq_right (fun h => ht ⟨t ∘ u, h⟩)
  refine (Finset.sum_congr rfl (fun x _ => hsum x)).trans
    (bigJFixed_tuple_contraction F hw V emb δ φ src dual last D m₀ d₀ j w k s e σ d hd
      u P ev' hleg ?_)
  intro x t
  by_cases ht : E (t ∘ u) = t
  · rw [show ev' x t = ev x (t ∘ u) from ite_eq_left ht, he, ht]
    refine congrArg (((-1 : ℂ)^inv) • ·) (Finset.sum_congr rfl ?_)
    intro v _
    rw [bigJFixed_free_product δ src dual D w k σ d t v u hfree]
    have hprod := fun a (ha : σ a ∈ (Finset.univ.map u)ᶜ) =>
      (congrFun ht (σ a)).symm.trans (hs (t ∘ u) a ha)
    have hp := Finset.prod_congr (s₁ := Finset.univ.filter (fun a => σ a ∈ (Finset.univ.map u)ᶜ))
      (g := fun a => src (w a) (v (σ a).castSucc))
      (f := fun a => if t (σ a) = k a then src (w a) (v (σ a).castSucc) else 0)
      rfl (fun a ha => ite_eq_left (hprod a (Finset.mem_filter.mp ha).2))
    rw [hp]
    rfl
  · have bad : ∃ a, σ a ∈ (Finset.univ.map u)ᶜ ∧ t (σ a) ≠ k a := by
      by_contra! hall
      apply ht
      funext i
      by_cases hi : i ∈ Finset.univ.map u
      · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hi
        exact hu _ _
      · have hi' := Finset.mem_compl.mpr hi
        obtain ⟨a, ha⟩ := (Finset.card_eq_one_iff_existsUnique.mp (hfree i hi').2).exists
        have ea := (Finset.mem_filter.mp ha).2
        subst i
        exact (hs _ a hi').trans (hall a hi').symm
    obtain ⟨a, ha, hne⟩ := bad
    rw [show ev' x t = 0 from ite_eq_right ht]
    symm
    refine (congrArg (((-1 : ℂ)^inv) • ·) (Finset.sum_eq_zero ?_)).trans (smul_zero _)
    intro v _
    rw [bigJFixed_free_product δ src dual D w k σ d t v u hfree]
    have hz : (∏ b ∈ Finset.univ.filter (fun b => σ b ∈ (Finset.univ.map u)ᶜ),
        if t (σ b) = k b then src (w b) (v (σ b).castSucc) else 0) = 0 :=
      Finset.prod_eq_zero (i := a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (ite_eq_right hne)
    rw [hz, mul_zero, zero_mul, zero_mul]

end HodgeAtoms

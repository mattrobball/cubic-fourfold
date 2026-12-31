module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api

public section
namespace HodgeAtoms
open scoped Classical

variable {Γ ν : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (t : Fin s → ℕ) (v : Fin (s+1) → ν)

/-- A degree-zero leg with one marking contributes just that marking's source. -/
theorem bigJFixed_free_leg (i : Fin s) (a : Fin m) (ha : σ a = i) (hd : d i = 0) :
    let L := Finset.univ.filter fun b => σ b = i
    let f := L.orderEmbOfFin rfl
    L.card = 1 →
    bigJFixed_leg δ src dual D L.card (d i) (fun b => k (f b)) (t i)
      (fun b => w (f b)) (v i.castSucc) =
      if t i = k a then src (w a) (v i.castSucc) else 0 := by
  intro L f h
  have hf (b : Fin L.card) : f b = a :=
    (Finset.card_eq_one_iff_existsUnique.mp h).unique
      (L.orderEmbOfFin_mem rfl b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  rw [bigJFixed_leg_def, dite_eq_left ⟨h,hd⟩]
  simp only [hf]

/-- Reindex the unoccupied slots by their unique free markings. -/
theorem bigJFixed_free_product (u : Fin n ↪ Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    (∀ i ∈ (Finset.univ.map u)ᶜ, d i = 0 ∧ (L i).card = 1) →
    (∏ i ∈ (Finset.univ.map u)ᶜ, bigJFixed_leg δ src dual D (L i).card (d i)
      (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) =
    ∏ a ∈ Finset.univ.filter (fun a => σ a ∈ (Finset.univ.map u)ᶜ),
      if t (σ a) = k a then src (w a) (v (σ a).castSucc) else 0 := by
  intro L f h
  symm
  refine Finset.prod_bij (fun a _ => σ a) (fun _ ha => (Finset.mem_filter.mp ha).2) ?_ ?_ ?_
  · intro a ha b _ hab
    apply (Finset.card_eq_one_iff_existsUnique.mp (h (σ a) (Finset.mem_filter.mp ha).2).2).unique
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
  · intro i hi
    obtain ⟨a,ha⟩ := (Finset.card_eq_one_iff_existsUnique.mp (h i hi).2).exists
    have e := (Finset.mem_filter.mp ha).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ hi⟩, e⟩
  · intro a ha
    have hx := h (σ a) (Finset.mem_filter.mp ha).2
    exact (bigJFixed_free_leg δ src dual D w k σ d t v (σ a) a rfl hx.1 hx.2).symm

end HodgeAtoms

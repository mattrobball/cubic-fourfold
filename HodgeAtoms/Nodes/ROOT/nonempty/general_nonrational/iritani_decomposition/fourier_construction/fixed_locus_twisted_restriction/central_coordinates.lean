module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_leg

public section
namespace HodgeAtoms
open scoped Classical

variable {Γ ν : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (t : Fin s → ℕ)

/-- Split the central basis expansion into occupied slots, degree-zero legs and output.
The descendant selector is applied only at the free slots. -/
theorem bigJFixed_central_coordinates [Fintype ν] (u : Fin n ↪ Fin s)
    (k₀ : Fin s → ℕ) (E : ν → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (r : Fin n → ν) (x : Fin (s+1) → ν → LaurentPolynomial ℂ)
    (T : (Fin (s+1) → ν) → LaurentPolynomial ℂ) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let free := (Finset.univ.map u)ᶜ
    (∀ i, i ∉ Set.range u ↔ (L i).card = 1 ∧ d i = 0) →
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) →
    (∀ l, x (u l).castSucc = E (r l)) →
    (∀ a, σ a ∈ free → x (σ a).castSucc = src (w a)) →
    x (Fin.last s) = last →
    (∏ i ∈ free, if t i = k₀ i then (1 : LaurentPolynomial ℂ) else 0) *
      (∑ v : Fin (s+1) → ν, (∏ i, x i (v i)) * T v) =
    ∑ v : Fin (s+1) → ν, (∏ l, E (r l) (v (u l).castSucc)) *
      (∏ i ∈ free, bigJFixed_leg δ src dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      last (v (Fin.last s)) * T v := by
  intro L f free h hk ho hf hl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  let y := fun i : Fin s => x i.castSucc (v i.castSucc)
  have occ : (∏ i ∈ Finset.univ.map u, y i) = ∏ l, E (r l) (v (u l).castSucc) := by
    rw [Finset.prod_map]
    simp only [y, ho]
  have leg (i) (hi : i ∈ free) :
      bigJFixed_leg δ src dual D (L i).card (d i) (fun a => k (f i a)) (t i)
        (fun a => w (f i a)) (v i.castSucc) = (if t i = k₀ i then 1 else 0) * y i := by
    have hh := (h i).mp (by simpa [free, Set.mem_range] using hi)
    obtain ⟨a,ha⟩ := (Finset.card_eq_one_iff_existsUnique.mp hh.1).exists
    obtain rfl := (Finset.mem_filter.mp ha).2
    rw [bigJFixed_free_leg δ src dual D w k σ d t v _ a rfl hh.2 hh.1, hk a hi]
    simp [y, hf a hi, ite_mul]
  rw [Fin.prod_univ_castSucc, hl, ← Finset.prod_mul_prod_compl (Finset.univ.map u) y,
    occ, Finset.prod_congr rfl leg, Finset.prod_mul_distrib]
  unfold free
  ac_rfl

end HodgeAtoms

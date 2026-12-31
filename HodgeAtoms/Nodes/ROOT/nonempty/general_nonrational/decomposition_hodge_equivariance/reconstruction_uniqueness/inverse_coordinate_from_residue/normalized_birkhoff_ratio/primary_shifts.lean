module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Order
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product

public section
namespace HodgeAtoms

/-- Finite decompositions of the cone bound the possible input indices in
the Fourier convolution, even after differentiating a bulk monomial. -/
theorem fourier_primary_shifts_finite
    {L J D H : Type} [AddCommGroup L] [LinearOrder J] [Zero H]
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (exponent : D → L) (hex : ∀ d, (exponent d, 0) ∈ A)
    (τ v : L → (J →₀ ℕ) → H)
    (hτ : ∀ l m, τ l m ≠ 0 → (l,m) ∈ A)
    (shift : J →₀ ℕ) (hv : ∀ l m, v l m ≠ 0 → (l,m + shift) ∈ A)
    (l : L) (m : J →₀ ℕ) :
    {s : L × (J →₀ ℕ) | ∃ (d : D) (ps : List (L × (J →₀ ℕ))),
      v s.1 s.2 ≠ 0 ∧ (∀ p ∈ ps, τ p.1 p.2 ≠ 0) ∧
      exponent d + (s.1 + (ps.map Prod.fst).sum) = l ∧ s.2 + (ps.map Prod.snd).sum = m}.Finite := by
  have hlist (ps : List (L × (J →₀ ℕ))) (h : ∀ p ∈ ps, τ p.1 p.2 ≠ 0) :
      ((ps.map Prod.fst).sum, (ps.map Prod.snd).sum) ∈ A := by
    induction ps with
    | nil => exact A.zero_mem
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact A.add_mem (hτ _ _ (h p (by simp))) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  refine ((bulkPairFinite A hA (l, m + shift)).image
    (fun p => (p.1.1, p.1.2 - shift))).subset ?_
  rintro ⟨x,n⟩ ⟨d,ps,hx,hps,hl,hm⟩
  refine ⟨((x,n + shift), (exponent d,0) + ((ps.map Prod.fst).sum,(ps.map Prod.snd).sum)),
    ⟨?_, hv x n hx, A.add_mem (hex d) (hlist ps hps)⟩, ?_⟩
  · refine Prod.ext ?_ ?_
    · exact (add_left_comm x (exponent d) _).trans hl
    · change n + shift + (0 + (ps.map Prod.snd).sum) = m + shift
      rw [zero_add, add_right_comm, hm]
  · simp
end HodgeAtoms

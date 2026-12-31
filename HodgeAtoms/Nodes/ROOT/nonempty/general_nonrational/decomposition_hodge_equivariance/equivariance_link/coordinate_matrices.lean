module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.transition

public section

namespace HodgeAtoms

/-- Suppose the block map `(x, y) ↦ d₁ x + ∑ d₂ l (y l)` intertwines the endomorphisms with matrices
`M`, `M₁`, `M₂`, its components are injective, and `c` is a basis of images of vectors `w` and `u` on
which `M` acts by a block matrix `U`. Then the coordinate matrices intertwine these matrices. -/
theorem coordinate_matrices_of_intertwining {k E E₁ E₂ J J₁ J₂ : Type*} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
    [Fintype J] [Fintype J₁] [Fintype J₂]
    {ιX ιZ : ℕ → Type} {m : ℕ} (l₀ : Fin m)
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))] [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (b : Module.Basis J k E) (b₁ : Module.Basis J₁ k E₁) (b₂ : Module.Basis J₂ k E₂)
    (d₁ : E₁ →ₗ[k] E) (d₂ : Fin m → E₂ →ₗ[k] E)
    (hd₁ : Function.Injective d₁) (hd₂ : ∀ l, Function.Injective (d₂ l))
    (M : Matrix J J k) (M₁ : Matrix J₁ J₁ k) (M₂ : Matrix J₂ J₂ k)
    (T : E →ₗ[k] E) (T₁ : E₁ →ₗ[k] E₁) (T₂ : E₂ →ₗ[k] E₂)
    (hT : ∀ a, T (b a) = ∑ j, M j a • b j) (hT₁ : ∀ a, T₁ (b₁ a) = ∑ j, M₁ j a • b₁ j)
    (hT₂ : ∀ a, T₂ (b₂ a) = ∑ j, M₂ j a • b₂ j)
    (h : ∀ (x : E₁) (y : Fin m → E₂), T (d₁ x + ∑ l, d₂ l (y l)) =
      d₁ (T₁ x) + ∑ l, d₂ l (T₂ (y l)))
    (c : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) k E)
    (w : (Σ q, ιX q) → E₁) (u : (Σ q, ιZ q) → E₂)
    (hw : ∀ s, d₁ (w s) = c (.inl s)) (hu : ∀ l s, d₂ l (u s) = c (.inr ⟨s.1, l, s.2⟩))
    (U : Matrix ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) k)
    (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) k) (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) k)
    (hUX : ∀ a b, U (.inl a) (.inl b) = UX a b) (hU1 : ∀ k b, U (.inr k) (.inl b) = 0)
    (hU0 : ∀ a k, U (.inl a) (.inr k) = 0)
    (hUZ : ∀ q q' l a b, U (.inr ⟨q, l, a⟩) (.inr ⟨q', l, b⟩) = UZ ⟨q, a⟩ ⟨q', b⟩)
    (hU2 : ∀ q q' l l' a b, l ≠ l' → U (.inr ⟨q, l, a⟩) (.inr ⟨q', l', b⟩) = 0)
    (hU : ∀ i, T (c i) = ∑ j, U j i • c j) :
    (Matrix.of fun i a => c.repr (b a) i) * M = U * (Matrix.of fun i a => c.repr (b a) i) ∧
    (Matrix.of fun i s => b₁.repr (w s) i) * UX = M₁ * (Matrix.of fun i s => b₁.repr (w s) i) ∧
    (Matrix.of fun i s => b₂.repr (u s) i) * UZ = M₂ * (Matrix.of fun i s => b₂.repr (u s) i) := by
  classical
  have hX (i : Σ q, ιX q) : T (c (.inl i)) = ∑ j, UX j i • c (.inl j) := by
    rw [hU, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Sum.inl)) (by
      rintro (s | s) _ hs
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ s)) hs
      · rw [hU1, zero_smul]), Finset.sum_image fun _ _ _ _ h => Sum.inl.inj h]
    exact Finset.sum_congr rfl fun j _ => by rw [hUX]
  have hZ (l : Fin m) (i : Σ q, ιZ q) : T (c (.inr ⟨i.1, l, i.2⟩)) =
      ∑ j : Σ q, ιZ q, UZ j i • c (.inr ⟨j.1, l, j.2⟩) := by
    have hinj : Function.Injective (fun s : Σ q, ιZ q =>
        (.inr ⟨s.1, l, s.2⟩ : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))) := by
      rintro ⟨q, s⟩ ⟨q', s'⟩ h
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h
    rw [hU, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun s : Σ q, ιZ q =>
        (.inr ⟨s.1, l, s.2⟩ : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))))) (by
      rintro (s | ⟨q, l', s⟩) _ hs
      · rw [hU0, zero_smul]
      · by_cases hl : l' = l
        · subst hl
          exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨q, s⟩ : Σ q, ιZ q))) hs
        · rw [hU2 _ _ _ _ _ _ hl, zero_smul]), Finset.sum_image fun _ _ _ _ h => hinj h]
    exact Finset.sum_congr rfl fun j _ => by rw [hUZ]
  have h₁ (x : E₁) : T (d₁ x) = d₁ (T₁ x) := by
    simpa using h x 0
  have h₂ (l : Fin m) (y : E₂) : T (d₂ l y) = d₂ l (T₂ y) := by
    have hs (F : E₂ →ₗ[k] E₂) : ∑ j, d₂ j (F ((Pi.single l y : Fin m → E₂) j)) = d₂ l (F y) := by
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
        (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same]
    have := h 0 (Pi.single l y)
    rw [map_zero, map_zero, zero_add, map_zero, zero_add, hs] at this
    simpa using (congrArg T (hs LinearMap.id)).symm.trans this
  refine ⟨?_, ?_, ?_⟩
  · exact reconstructed_transition_intertwines T c c.linearIndependent b _
      (fun a => (c.sum_repr (b a)).symm) M U hT hU
  · refine reconstructed_transition_intertwines T₁ b₁ b₁.linearIndependent w _
      (fun a => (b₁.sum_repr (w a)).symm) UX M₁ (fun a => hd₁ ?_)
      hT₁
    rw [← h₁, hw, hX, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hw]
  · refine reconstructed_transition_intertwines T₂ b₂ b₂.linearIndependent u _
      (fun a => (b₂.sum_repr (u a)).symm) UZ M₂ (fun a => hd₂ l₀ ?_)
      hT₂
    rw [← h₂, hu, hZ, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hu]

end HodgeAtoms

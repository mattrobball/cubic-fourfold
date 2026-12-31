module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.mode_support
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.mode_finsum

public section
namespace HodgeAtoms

/-- Extend the normalized polynomials along the curve and mode coordinates by zero.
The extension has chamber support and its string exponential recovers the full image. -/
theorem divisorModeSum_normalized (F : Type) [TopologicalSpace F]
    {D L M : Type} [AddCommGroup L] (coord : D → L) (s : L)
    (hinj : Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • s))
    (C : AddSubmonoid L) (hs : s ∈ C)
    (p : D → M → LaurentPolynomial (OrdinaryModeRing F))
    (out : L → M → ℤ → OrdinaryCohomologyRing F ℂ)
    (hon : ∀ d m n z, out (coord d + n • s) m z = (divisorModeSum F (p d m) n).coeff z)
    (hoff : ∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) → ∀ m z, out l m z = 0)
    (hsupp : ∀ l, l ∉ C → ∀ m z, out l m z = 0) :
    ∃ v : L → M → OrdinaryModeRing F,
      (∀ d m (n : ℤ), v (coord d + n • s) m = (p d m).coeff (-n)) ∧
      (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) → ∀ m, v l m = 0) ∧
      (∀ l, l ∉ C → ∀ m, v l m = 0) ∧
      ∀ l m z, let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
        (v (l - i • s) m).coeff (z + i)
      (Function.support term).Finite ∧ out l m z = ∑ᶠ i, term i := by
  classical
  let e := fun u : D × ℤ => coord u.1 + u.2 • s
  let v := Function.extend e (fun u m => (p u.1 m).coeff (-u.2)) (fun _ _ => 0)
  have hval (d : D) (m : M) (n : ℤ) : v (coord d + n • s) m = (p d m).coeff (-n) :=
    congrFun (hinj.extend_apply (fun u m => (p u.1 m).coeff (-u.2)) (fun _ _ => 0) (d,n)) m
  have hz (l : L) (h : ¬∃ u, e u = l) (m : M) : v l m = 0 := by
    dsimp only [v]
    rw [Function.extend_apply' _ _ _ h]
  refine ⟨v, hval, hz, ?_, ?_⟩
  · intro l hl m
    by_cases h : ∃ u, e u = l
    · obtain ⟨⟨d,n⟩, rfl⟩ := h
      change v (coord d + n • s) m = 0
      rw [hval]
      by_contra hn
      have hm (k : ℤ) (hk : divisorModeSum F (p d m) k ≠ 0) : coord d + k • s ∈ C := by
        by_contra hc
        apply hk
        apply LaurentPolynomial.ext
        intro z
        rw [← hon, hsupp _ hc]
        rfl
      have he := divisorModeSum_support F C (coord d) s hs (p d m) hm _ hn
      rw [neg_neg] at he
      exact hl he
    exact hz l h m
  · intro l m z term
    by_cases h : ∃ u, e u = l
    · obtain ⟨⟨d,n⟩, rfl⟩ := h
      have ht : term = fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
          ((p d m).coeff ((i : ℤ) - n)).coeff (z + i) := by
        funext i
        dsimp only [term, e]
        rw [← natCast_zsmul, add_sub_assoc, ← sub_smul, hval, neg_sub]
      rw [ht]
      change _ ∧ out (coord d + n • s) m z = _
      rw [hon]
      exact divisorModeSum_coeff_finsum F _ _ _
    have ht : term = 0 := by
      funext i
      have hi : ¬∃ u, e u = l - i • s := by
        rintro ⟨⟨d,n⟩, he⟩
        apply h
        refine ⟨(d,n+i), ?_⟩
        dsimp only [e] at he ⊢
        rw [add_smul, natCast_zsmul, ← add_assoc, he, sub_add_cancel]
      simp [term, hz _ hi]
    rw [ht, hoff l h]
    simp


end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.cutoff
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Algebra.Polynomial.Basic

public section

namespace HodgeAtoms

/-- Deep levels of a filtration spanned by shifted words of positive inputs are sent by a word
map to zero below an energy cut, once a nonzero value at an exponent forces a nonzero positive
input coefficient whose exponent, translated by the word, differs from the given exponent by an
element of the cone. This is the generic cutoff step shared by the base and centre extensions.
The predicate `Gen` packages whatever an application needs of a generator (for the master
Fourier filtration: a full homogeneous input); it is only used through the four displayed
consequences. -/
theorem fourierPositiveInputWeight_cutoff_bound {V D I Λ Rat A : Type} [AddCommGroup V]
    [Module ℂ V] [Finite I] [AddCommGroup Λ] [Semiring A] [Module ℂ A]
    (Q : AddSubmonoid Λ) (E : Λ →+ ℝ) (hE : ∀ q ∈ Q, 0 ≤ E q)
    (hfin : ∀ t : ℝ, {q : Λ | q ∈ Q ∧ E q < t}.Finite) (yΛ : Λ) (hy : 0 < E yΛ)
    (wt : Λ → ℤ) (coord : D → Λ) (bulk : (I ×ₗ ℕ) → ℤ) (degree : I → ℕ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 < b)
    (G : ℤ → Submodule ℂ V) (K : ∀ w, ℕ → Submodule ℂ (G w))
    (word : ℕ → ℕ → Rat → V)
    (φ : ∀ w, (G w) →ₗ[ℂ] ((Λ × ℤ) → ((I ×ₗ ℕ) →₀ ℕ) → Polynomial A))
    (Gen : ℤ → ℕ → ℕ → (D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) → Rat → Prop)
    (hGenFPW : ∀ (w0 : ℤ) (i j : ℕ)
      (p : D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) (R : Rat), Gen w0 i j p R →
      FourierPositiveInputWeight (fun d => wt (coord d)) bulk degree w0 p)
    (hGenQ : ∀ (w0 : ℤ) (i j : ℕ)
      (p : D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) (R : Rat), Gen w0 i j p R →
      ∀ d m, p d m ≠ 0 → coord d ∈ Q)
    (hK : ∀ (w : ℤ) (k : ℕ) (v : G w), v ∈ K w k →
      v.val ∈ Submodule.span ℂ {x | ∃ i j : ℕ, ∃ p : D → ((I ×ₗ ℕ) →₀ ℕ) →
        ((I × ℕ) →₀ Polynomial ℂ), ∃ R : Rat, k ≤ i + j ∧
        Gen (w - a * (i : ℤ) - b * (j : ℤ)) i j p R ∧ x = word i j R})
    (hgenG : ∀ (w0 : ℤ) (i j : ℕ) (p : D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
      (R : Rat), Gen w0 i j p R → word i j R ∈ G (w0 + a * (i : ℤ) + b * (j : ℤ)))
    (hφ : ∀ (w : ℤ) (i j : ℕ) (p : D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
      (R : Rat), Gen (w - a * (i : ℤ) - b * (j : ℤ)) i j p R → ∀ hv : word i j R ∈ G w,
      ∀ (L : Λ) (t : ℤ) (m : (I ×ₗ ℕ) →₀ ℕ), φ w ⟨word i j R, hv⟩ (L, t) m ≠ 0 →
      ∃ d m', m' ≤ m ∧ p d m' ≠ 0 ∧ L - i • yΛ - coord d ∈ Q) :
    ∀ (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v ∈ K w k, ∀ l : Λ, E l < cut →
      ∀ m : (I ×ₗ ℕ) →₀ ℕ, m.sum (fun _ e => e) < cut →
      (∀ n ∈ m.support, n.2 < cut) → ∀ t : ℤ, φ w v (l, t) m = 0 := by
  intro w cut
  obtain ⟨k, hk⟩ := fourierPositiveInputWeight_exists_cutoff Q E hE hfin yΛ hy wt coord bulk
    degree a b w ha hb cut
  refine ⟨k, fun v hv l hl m hm hm2 t => ?_⟩
  have hle : Submodule.span ℂ {x | ∃ i j : ℕ, ∃ p : D → ((I ×ₗ ℕ) →₀ ℕ) →
        ((I × ℕ) →₀ Polynomial ℂ), ∃ R : Rat, k ≤ i + j ∧
        Gen (w - a * (i : ℤ) - b * (j : ℤ)) i j p R ∧ x = word i j R} ≤ G w := by
    rw [Submodule.span_le]
    rintro x ⟨i, j, p, R, -, hgen, rfl⟩
    have h := hgenG (w - a * (i : ℤ) - b * (j : ℤ)) i j p R hgen
    have heq : w - a * (i : ℤ) - b * (j : ℤ) + a * (i : ℤ) + b * (j : ℤ) = w := by ring
    rwa [heq] at h
  have key : ∀ x, x ∈ Submodule.span ℂ {x | ∃ i j : ℕ, ∃ p : D → ((I ×ₗ ℕ) →₀ ℕ) →
        ((I × ℕ) →₀ Polynomial ℂ), ∃ R : Rat, k ≤ i + j ∧
        Gen (w - a * (i : ℤ) - b * (j : ℤ)) i j p R ∧ x = word i j R} →
      ∀ hxG : x ∈ G w, φ w ⟨x, hxG⟩ (l, t) m = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, j, p, R, hij, hgen, rfl⟩ := hx
      intro hxG
      by_contra hne
      obtain ⟨d, m', hm', hpd, hmem⟩ := hφ w i j p R hgen hxG l t m hne
      exact hpd (hk i j hij p (hGenFPW _ i j p R hgen) (hGenQ _ i j p R hgen) l hl m hm hm2 d
        m' hm' hmem)
    | zero =>
      intro hxG
      have h0 : (⟨0, hxG⟩ : G w) = 0 := Subtype.ext rfl
      rw [h0]; simp
    | add x y hx hy ihx ihy =>
      intro hxG
      have h1 : φ w ⟨x + y, hxG⟩ (l, t) m =
          φ w ⟨x, hle hx⟩ (l, t) m + φ w ⟨y, hle hy⟩ (l, t) m := by
        have hxy : (⟨x + y, hxG⟩ : G w) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
        rw [hxy, map_add]
        rfl
      rw [h1, ihx (hle hx), ihy (hle hy), add_zero]
    | smul c x hx ihx =>
      intro hxG
      have h1 : φ w ⟨c • x, hxG⟩ (l, t) m = c • φ w ⟨x, hle hx⟩ (l, t) m := by
        have hcx : (⟨c • x, hxG⟩ : G w) = c • ⟨x, hle hx⟩ := rfl
        rw [hcx, map_smul]
        rfl
      rw [h1, ihx (hle hx), smul_zero]
  exact key v.val (hK w k v hv) v.property

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.push_split_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.projected_pairs

public noncomputable section
namespace HodgeAtoms

/-- Project a signed convolution of columns, with the right column
evaluated at inverse-loop degree zero, along the curve lattice. -/
theorem push_fourier_columns {B L J K V : Type} [AddCommGroup B] [AddCommGroup L]
    [LinearOrder J] [Fintype K] [AddCommGroup V] [Module ℂ V]
    (D : AddSubmonoid L) (e : D →+ ℝ)
    (he : ∀ d : D, d ≠ 0 → 0 < e d) (hf : ∀ C, {d : D | e d < C}.Finite)
    (P : B →+ L × ℤ) (basis : Module.Basis K ℂ V)
    (F : B × (L × ℤ) → (J →₀ ℕ) → ℤ → V)
    (G : K → B × (L × ℤ) → (J →₀ ℕ) → ℤ → V)
    (sign : (J →₀ ℕ) → (J →₀ ℕ) → ℤ)
    (hs : ∀ u m, sign u m ≠ 0 → u ≤ m)
    (hF : ∀ x u, {a | F (a,x - P a) u 0 ≠ 0}.Finite)
    (hG : ∀ x u z, {a | (fun i => G i (a,x - P a) u z) ≠ 0}.Finite)
    (a : L → (J →₀ ℕ) → ℤ) (b : L → (J →₀ ℕ) → ℤ → ℤ)
    (ha : ∀ d k u t, F (t,(d,k) - P t) u 0 ≠ 0 → d ∈ D ∧ a d u ≤ k)
    (hb : ∀ d k u z t, (fun i => G i (t,(d,k) - P t) u z) ≠ 0 → d ∈ D ∧ b d u z ≤ k)
    (h : ∀ l m z, F l m z = ∑ᶠ s : (B × (L × ℤ)) × (J →₀ ℕ), sign s.2 m •
        (∑ i, basis.repr (F s.1 s.2 0) i • G i (l - s.1) (m - s.2) z))
    (l : L × ℤ) (m : J →₀ ℕ) (z : ℤ) :
    (∑ᶠ t, F (t,l - P t) m z) = ∑ᶠ s : (L × ℤ) × (J →₀ ℕ), sign s.2 m •
      (∑ i, basis.repr (∑ᶠ t, F (t,s.1 - P t) s.2 0) i •
        ∑ᶠ t, G i (t,l - s.1 - P t) (m - s.2) z) := by
  let op (u : J →₀ ℕ) : V →+ (K → V) →+ V :=
    AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
      (fun w => sign u m • ∑ i, basis.repr v i • w i)
      (by intro x y; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]))
      (by
        intro v w
        ext x
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, Finsupp.add_apply,
          add_smul, Finset.sum_add_distrib, smul_add])
  let R := fun x u => F x u 0
  let T := fun x u i => G i x (m-u) z
  have hT : ∀ x u, {t | T (t,x - P t) u ≠ 0}.Finite := fun x u => hG x (m-u) z
  have hfin : {s : (L × ℤ) × (J →₀ ℕ) | ∃ t r, op s.2 (R (t,s.1 - P t) s.2)
      (T (r,l - s.1 - P r) s.2) ≠ 0}.Finite := by
    apply laurent_projected_pairs_finite D e he hf l m a (fun d u => b d u z)
    rintro ⟨⟨d,k⟩,u⟩ ⟨t,r,hn⟩
    change op u (R (t,(d,k) - P t) u) (T (r,l - (d,k) - P r) u) ≠ 0 at hn
    have h₁ := ha d k u t (fun hz => hn (by unfold R; rw [hz, map_zero]; rfl))
    have h₂ := hb (l.1-d) (l.2-k) (m-u) z r (fun hz => hn (by
      change op u _ (fun i => G i (r,(l.1-d,l.2-k) - P r) (m-u) z) = 0
      rw [hz, map_zero]))
    exact ⟨h₁.1,h₂.1,hs u m (fun hz => hn (by simp [op,hz])),h₁.2,h₂.2⟩
  refine (finsum_congr (fun t => h (t,l - P t) m z)).trans ?_
  refine (push_split_convolution P l op R T hF hT hfin).trans ?_
  refine finsum_congr fun s => ?_
  simp only [op, AddMonoidHom.mk'_apply, finsum_apply (hT (l - s.1) s.2)]
  rfl

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.push_columns
public noncomputable section
namespace HodgeAtoms

/-- Projection commutes with a shifted connection equation. The additive
map combines adjacent loop degrees and may depend on the total weight. -/
theorem projected_connection_convolution {B L J K V : Type} [AddCommGroup B] [AddCommGroup L]
    [LinearOrder J] [Fintype K] [AddCommGroup V] [Module ℂ V]
    (D : AddSubmonoid L) (e : D →+ ℝ)
    (he : ∀ d : D, d ≠ 0 → 0 < e d) (hf : ∀ C, {d : D | e d < C}.Finite)
    (P : B →+ L × ℤ) (basis : Module.Basis K ℂ V)
    (G : K → B × (L × ℤ) → (J →₀ ℕ) → ℤ → V)
    (sign : (J →₀ ℕ) → (J →₀ ℕ) → ℤ)
    (hs : ∀ u m, sign u m ≠ 0 → u ≤ m)
    (hcols : ∀ d m z i, ∃ (S : Set B) (k₀ : ℤ), S.Finite ∧ ∀ t k,
      G i (t,(d,k) - P t) m z ≠ 0 → t ∈ S ∧ d ∈ D ∧ k₀ ≤ k)
    (j : K) (shift : J →₀ ℕ) (A : L × ℤ → (J →₀ ℕ) → V × V →+ V) :
    let F := fun (x : B × (L × ℤ)) m (z : ℤ) => A (x.2 + P x.1) m
      (G j x (m+shift) (z-1), G j x m z)
    let col := fun i l m z => ∑ᶠ t, G i (t,l - P t) m z
    let out := fun l m (z : ℤ) => A l m (col j l (m+shift) (z-1),col j l m z)
    (∀ l m z, F l m z = ∑ᶠ s : (B × (L × ℤ)) × (J →₀ ℕ), sign s.2 m •
      (∑ i, basis.repr (F s.1 s.2 0) i • G i (l - s.1) (m - s.2) z)) →
    ∀ l m z, out l m z = ∑ᶠ s : (L × ℤ) × (J →₀ ℕ), sign s.2 m •
      (∑ i, basis.repr (out s.1 s.2 0) i • col i (l - s.1) (m - s.2) z) := by
  classical
  intro F col out h l m z
  have hbound : ∀ d m z, ∃ (S : Set B) (k₀ : ℤ), S.Finite ∧ ∀ t k i,
      G i (t,(d,k) - P t) m z ≠ 0 → t ∈ S ∧ d ∈ D ∧ k₀ ≤ k := by
    intro d u n
    choose T a hT ha using hcols d u n
    refine ⟨⋃ i, T i, -((Finset.univ.sup fun i => (-a i).toNat : ℕ) : ℤ),
      Set.finite_iUnion hT, ?_⟩
    intro t k i hi
    obtain ⟨ht,hd,hk⟩ := ha i t k hi
    refine ⟨Set.mem_iUnion.mpr ⟨i,ht⟩,hd,?_⟩
    have hsup : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    omega
  choose S b hS hb using hbound
  have hg (x : L × ℤ) u n t (h₀ : (fun i => G i (t,x-P t) u n) ≠ 0) :
      t ∈ S x.1 u n ∧ x.1 ∈ D ∧ b x.1 u n ≤ x.2 := by
    by_contra hn
    exact h₀ (funext fun i => by
      by_contra hi
      exact hn (hb x.1 u n t x.2 i hi))
  let pair (x : L × ℤ) u n t := (G j (t,x-P t) (u+shift) (n-1), G j (t,x-P t) u n)
  have hp (x : L × ℤ) u n t (hn : pair x u n t ≠ 0) :
      (t ∈ S x.1 (u+shift) (n-1) ∪ S x.1 u n) ∧ x.1 ∈ D ∧
      min (b x.1 (u+shift) (n-1)) (b x.1 u n) ≤ x.2 := by
    by_cases hx : G j (t,x-P t) (u+shift) (n-1) = 0
    · have hy : G j (t,x-P t) u n ≠ 0 := fun hy => hn (Prod.ext hx hy)
      obtain ⟨ht,hm,hk⟩ := hb x.1 u n t x.2 j hy
      exact ⟨Or.inr ht,hm,(min_le_right _ _).trans hk⟩
    · obtain ⟨ht,hm,hk⟩ := hb x.1 (u+shift) (n-1) t x.2 j hx
      exact ⟨Or.inl ht,hm,(min_le_left _ _).trans hk⟩
  have hpf (x : L × ℤ) u n : Function.HasFiniteSupport (pair x u n) :=
    ((hS x.1 (u+shift) (n-1)).union (hS x.1 u n)).subset fun t ht => (hp x u n t ht).1
  have hproj (x : L × ℤ) u n : out x u n = ∑ᶠ t, F (t,x-P t) u n := by
    have hfst := map_finsum (AddMonoidHom.fst V V) (hpf x u n)
    have hsnd := map_finsum (AddMonoidHom.snd V V) (hpf x u n)
    have heq : (col j x (u+shift) (n-1),col j x u n) = ∑ᶠ t, pair x u n t :=
      Prod.ext hfst.symm hsnd.symm
    unfold out
    rw [heq, map_finsum _ (hpf x u n)]
    refine finsum_congr fun t => ?_
    simp only [F,sub_add_cancel,pair]
  have hne (x : L × ℤ) u t (hn : F (t,x-P t) u 0 ≠ 0) : pair x u 0 t ≠ 0 := by
    intro hz
    apply hn
    change A (x-P t+P t) u (pair x u 0 t) = 0
    rw [hz,map_zero]
  rw [hproj]
  refine (push_fourier_columns D e he hf P basis F G sign hs
    (fun x u => (hpf x u 0).subset fun t ht => hne x u t ht)
    (fun x u n => (hS x.1 u n).subset fun t ht => (hg x u n t ht).1)
    (fun d u => min (b d (u+shift) (0-1)) (b d u 0)) b
    (fun d k u t ht => (hp (d,k) u 0 t (hne _ _ _ ht)).2)
    (fun d k u n t ht => (hg (d,k) u n t ht).2) h l m z).trans ?_
  refine finsum_congr fun s => ?_
  rw [hproj]
  <;> rfl

end HodgeAtoms

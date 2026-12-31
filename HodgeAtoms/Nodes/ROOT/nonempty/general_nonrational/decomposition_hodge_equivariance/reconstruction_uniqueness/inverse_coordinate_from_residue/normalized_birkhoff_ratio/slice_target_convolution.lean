module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_left_matrix

public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms

/-- A signed sum of constant columns in one block acts by left matrix multiplication.
The scalar twist of the input is absorbed into the right matrix. -/
theorem slice_target_convolution
    {J L I H : Type} [LinearOrder J] [Fintype J] [AddCommGroup L]
    [Fintype I] [AddCommGroup H] [Module ℂ H]
    (p : J → ZMod 2) (D : AddSubmonoid L) (e : D →+ ℝ)
    (θ : J → ℤ) (hp : ∀ a, Odd (θ a) ↔ p a = 1) (δ : J → ℕ)
    (pick : I → J) (hinj : Function.Injective pick) (β : Module.Basis I ℂ H) :
    let R := NovikovSeries (SuperMvPowerSeries p (AlgHom.id
      (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) _ e
    ∀ (X Y : Matrix J J R)
    (_ : ∀ i j d m k w, w ≠ 0 → ((((X i j).coeff d).coeff m).coeff k).coeff w = 0)
    (i : I) (j : J) (d : D) (m : J →₀ ℕ) (k : ℤ) (n : ℤ) (_ : OddSquarefree p m)
    (b : ℕ),
    let c (r : J) := (-1 : ℂ) ^ (b * (δ r + 1))
    let get (a : R) (t : ℤ) (l : L × ℤ) (u : J →₀ ℕ) : ℂ :=
      if h : l.1 ∈ D then ((((a.coeff ⟨l.1,h⟩).coeff u).coeff l.2).coeff t) else 0
    let left (a : R) (t : ℤ) (l : L × ℤ) (u : J →₀ ℕ) (r : J) :=
      (-1 : ℂ) ^ (oddDegree p u * δ r) * get a t l u
    (∀ r l u, get (X (pick i) r) 0 l u ≠ 0 →
      (oddDegree p u : ZMod 2) = δ (pick i) + ((δ r + b : ℕ) : ZMod 2)) →
    (∀ r l u, get (Y r j) n l u ≠ 0 → (oddDegree p u : ZMod 2) = δ r + (δ j : ZMod 2)) →
    (∀ r ∉ Set.range pick, ∀ l u, get (X (pick i) r) 0 l u = 0) →
    ∀ (σ : (J →₀ ℕ) → ℂ) (v : (L × ℤ) → (J →₀ ℕ) → H)
      (col : I → (L × ℤ) → (J →₀ ℕ) → H),
    (∀ r l u, σ u * β.repr (v l u) r = left (Y (pick r) j) n l u (pick r)) →
    (∀ r l u, u ≤ m → β.repr (col r l u) i =
      c (pick r) * left (X (pick i) (pick r)) 0 l u (pick i)) →
    let term (s : (L × ℤ) × (J →₀ ℕ)) := if s.2 ≤ m then
      ((-1 : ℂ) ^ bulkCrossExp θ s.2 (m - s.2) * σ s.2) •
        ∑ r, β.repr (v s.1 s.2) r • col r ((d.val,k) - s.1) (m - s.2) else 0
    Function.HasFiniteSupport term →
      β.repr (∑ᶠ s, term s) i = c j * left ((X * Y) (pick i) j) n (d.val,k) m (pick i) := by
  intro R X Y hx i j d m k n hm b c get left hX hY hoff σ v col hv hc term hfin
  let ev : H →+ ℂ :=
    { toFun := fun z => β.repr z i
      map_zero' := by simp
      map_add' := by intro u w; rw [map_add, Finsupp.add_apply] }
  change ev (∑ᶠ s, term s) = _
  rw [map_finsum ev hfin]
  refine Eq.trans ?_ (loop_left_matrix_convolution p D e θ hp δ X Y hx (pick i) j d m k n hm b hX hY)
  refine finsum_congr fun s => ?_
  have hgood : ∀ a, Odd (θ a) → m a ≤ 1 :=
    fun a h => oddSquarefree_iff.mp hm a ((hp a).mp h)
  by_cases hu : s.2 ≤ m
  · unfold term
    dsimp only
    rw [ite_eq_left hu, ite_eq_left (And.intro hu hgood), bulkKoszulSign_sort_append, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    change β.repr (((-1 : ℂ) ^ bulkCrossExp θ s.2 (m - s.2) * σ s.2) •
        ∑ r, β.repr (v s.1 s.2) r • col r ((d.val,k) - s.1) (m - s.2)) i =
      (-1 : ℂ) ^ bulkCrossExp θ s.2 (m - s.2) * ∑ r, (c r * left (Y r j) n s.1 s.2 r) *
        left (X (pick i) r) 0 ((d.val,k) - s.1) (m-s.2) (pick i)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Finsupp.finsetSum_apply,
      mul_assoc, Finset.mul_sum]
    apply congrArg ((-1 : ℂ) ^ bulkCrossExp θ s.2 (m - s.2) * ·)
    refine Fintype.sum_of_injective pick hinj _ _ ?_ ?_
    · intro r hr
      simp only [left, hoff r hr, mul_zero]
    · intro r
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hc r _ _ (tsub_le_self : m - s.2 ≤ m),
        ← mul_assoc, hv]
      ac_rfl
  · simp [term, hu]

end HodgeAtoms

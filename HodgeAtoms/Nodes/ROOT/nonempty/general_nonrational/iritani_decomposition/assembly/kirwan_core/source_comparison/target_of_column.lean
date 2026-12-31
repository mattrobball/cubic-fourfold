module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent

/-!
A column of coefficient arrays that is homogeneous of the right weight gives an element of the
positive Laurent target.
-/

public section

open scoped DirectSum BigOperators

namespace HodgeAtoms

/-- A finite column of coefficient arrays, indexed by curve classes, bulk monomials and exponents,
whose nonzero entries have the weight of a homogeneous column, consists of the coordinates of an
element of the positive Laurent target. -/
theorem exists_target_of_homogeneous_column {F L J M K : Type} [TopologicalSpace F] [Fintype K]
    {d : {a : ℕ // 0 < a} → ℕ} (allowed : L × ℤ → Prop) (wt : L → ℤ) {du : ℤ} (hdu : du < 0)
    (θ : J → ℤ) (w : ℤ) (val : M → L) (hval : Function.Injective val)
    (hallowed : ∀ β k, allowed (val β, k)) (enum : {n : ℕ // 0 < n} ≃ J)
    (hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
    (b : K → OrdinaryCohomologyRing F ℂ) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (sgn : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)} → ℤ)
    (x : K → M → ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)} → ℕ → ℤ → ℂ)
    (hx : ∀ i β ν z k, x i β ν z k ≠ 0 →
      wt (val β) + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
        ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w - deg i) :
    ∃ v : fourierTargetPositivePiece F L J allowed (fun l => wt l.1 + l.2 * du) θ w,
      ∀ β ν z k, (v.val (val β, k) (ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1)).coeff z = sgn ν • ∑ i, x i β ν z k • b i := by
  classical
  have hodd : ∀ n, Odd (θ (enum n)) → Odd (d n) := by
    intro n hn
    rw [hθ] at hn
    obtain ⟨m, hm⟩ := hn
    have : Odd (d n : ℤ) := ⟨-m, by omega⟩
    exact (Int.odd_natCast _).mp this
  obtain ⟨v, hv, -⟩ := exists_fourierTargetPositivePiece_of_array (F := F) allowed wt du hdu θ w val
    hval hallowed (fun ν : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)} =>
        ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1)
    (enumerationExponent_injective d enum)
    (fun ν j hj => by
      obtain ⟨n, rfl⟩ := enum.surjective j
      exact (mem_range_enumerationExponent_iff d enum _).mp ⟨ν, rfl⟩ n (hodd n hj))
    b deg hb sgn x (fun i β ν z k hne => by
      have h1 := enumerationExponent_sum d enum θ ν
      simp only [nsmul_eq_mul, hθ] at h1
      have h2 := hx i β ν z k hne
      refine Eq.trans ?_ (sub_eq_iff_eq_add.mp h2.symm).symm
      rw [h1]
      ring)
  exact ⟨v, hv⟩

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
public import Mathlib.Analysis.SpecialFunctions.Exponential
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_embedding
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_coefficient
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_shift
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]

omit [LinearOrder I] in
/-- The divisor sum for one unmarked index, with the Laurent cutoff incorporated. -/
theorem hasSum_marked_index (f : (I →₀ ℕ) → ℕ → V) (i₀ : I) (δ c a : ℂ)
    (N : V →ₗ[ℂ] V)
    (hf : ∀ P j, ((P i₀ : ℂ) + 1) • f (P + Finsupp.single i₀ 1) j =
      δ • f P j + if j = 0 then 0 else N (f P (j - 1)))
    (P : I →₀ ℕ) (k z : ℤ) (M : ℕ) (hM : (k - z).toNat < M) (coord : V →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => coord (if z ≤ k then
      (((P i₀ + n).choose n : ℂ) * (a * c ^ n)) •
        f (P + Finsupp.single i₀ n) (k - z).toNat else 0))
      (∑ j ∈ Finset.range M, coord ((c ^ j / (j.factorial : ℂ)) •
        (N ^ j) (if z + j ≤ k then (Complex.exp (c * δ) * a) •
          f P (k - (z + j)).toNat else 0))) := by
  by_cases hz : z ≤ k
  · have he := (hasSum_choose_smul_add_single f i₀ δ c N hf P (k - z).toNat M hM coord).mul_left a
    have ht : a * (Complex.exp (c * δ) * ∑ j ∈ Finset.range M,
        (c ^ j / (j.factorial : ℂ)) * coord
          (if j ≤ (k - z).toNat then (N ^ j) (f P ((k - z).toNat - j)) else 0)) =
        ∑ j ∈ Finset.range M, coord ((c ^ j / (j.factorial : ℂ)) •
          (N ^ j) (if z + j ≤ k then (Complex.exp (c * δ) * a) •
            f P (k - (z + j)).toNat else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z + j ≤ k
      · rw [ite_eq_left hj, ite_eq_left (show j ≤ (k - z).toNat by omega),
          show (k - (z + j)).toNat = (k - z).toNat - j by omega]
        simp only [map_smul, smul_eq_mul]
        ring
      · simp only [ite_eq_right hj, ite_eq_right (show ¬j ≤ (k - z).toNat by omega),
          map_zero, smul_zero, mul_zero]
    rw [← ht]
    refine he.congr_fun fun n => ?_
    rw [ite_eq_left hz]
    simp only [map_smul, smul_eq_mul]
    ring
  · have hn (j : ℕ) : ¬ z + j ≤ k := by omega
    simp only [ite_eq_right hz, ite_eq_right (hn _), map_zero, smul_zero, Finset.sum_const_zero]
    exact hasSum_zero

variable {G G' D : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {T : TwistData G} {T' : TwistData G'}

/-- At a fixed exponent, summing over all marks exponentiates the Novikov character
and applies the Laurent exponential of the lowering operator. -/
theorem hasSum_twistValue_marked [Finite I]
    (φ : G →+ G') (π : G' → G) (hπ : ∀ p, π (φ p) = p) (s : G')
    (hind : ∀ p q : G, ∀ m n : ℕ, φ p + m • s = φ q + n • s → p = q ∧ m = n)
    (hs : ∀ q, T'.sgn q s = 1) (hg : ∀ q, T'.good q → T'.good (q + s))
    (ι : TwistSeries T →+* TwistSeries T')
    (hι : ∀ f q, (ι f).coeff q = if φ (π q) = q then f.coeff (π q) else 0)
    (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (x : I → TwistSeries T) (w : ℕ → I → TwistSeries T)
    {rk : G →+ ℤ} (hfin : TwistFinite rk E x w)
    (i₀ : I) (hx : ∀ i, x i * x i₀ = x i₀ * x i)
    (η : TwistSeries T') (hc : ∀ f, f * η = η * f) (c : ℂ)
    (hη : ∀ q, η.coeff q = if q = s then c else 0)
    (δ : D → ℂ) (N : V →ₗ[ℂ] V)
    (hS : ∀ t d P j, ((P i₀ : ℂ) + 1) • S t (d, P + Finsupp.single i₀ 1) j =
      δ d • S t (d, P) j + if j = 0 then 0 else N (S t (d, P) (j - 1)))
    (p : G) (z : ℤ) (coord : V →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => coord (twistValue (fun d => ι (E d)) S
        (Function.update (fun i => ι (x i)) i₀ (ι (x i₀) + η))
        (fun k t => ι (w k t)) z (φ p + n • s)))
      (coord (∑ᶠ j : ℕ, (c ^ j / (j.factorial : ℂ)) • (N ^ j)
        (twistValue (fun d => Complex.exp (c * δ d) • E d) S x w (z + j) p))) := by
  let Q := (D × (I →₀ ℕ)) × (ℕ × I)
  let A : Q → ℂ := fun q => (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p
  obtain ⟨F, hF⟩ := hfin.exists_finset_coeff p
  let M := F.sup (fun q => ((q.2.1 : ℤ) - z).toNat) + 1
  have hM (q : Q) (hq : q ∈ F) : ((q.2.1 : ℤ) - z).toNat < M :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Q => ((q.2.1 : ℤ) - z).toNat) hq)
  let E' : D → TwistSeries T := fun d => Complex.exp (c * δ d) • E d
  have hE (q : Q) : (E' q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p =
      Complex.exp (c * δ q.1.1) * A q := by
    dsimp only [E', A]
    rw [smul_mul_assoc, smul_mul_assoc, TwistSeries.coeff_smul]
  have hF' : ∀ q ∉ F, (E' q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p = 0 := by
    intro q hq
    rw [hE, show A q = 0 from hF _ hq, mul_zero]
  have hcut : Function.support (fun j : ℕ => (c ^ j / (j.factorial : ℂ)) • (N ^ j)
      (twistValue E' S x w (z + j) p)) ⊆ ↑(Finset.range M) := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra hn
    apply hj
    have hv : twistValue E' S x w (z + j) p = 0 := by
      rw [twistValue_eq_sum _ _ _ _ _ _ F hF']
      refine Finset.sum_eq_zero fun q hq => ?_
      have := hM q hq
      exact ite_eq_right (by omega)
    simp only [hv, map_zero, smul_zero]
  have hcomm (i : I) : ι (x i) * ι (x i₀) = ι (x i₀) * ι (x i) := by
    rw [← map_mul, hx, map_mul]
  have hdiag (n : ℕ) (q : Q) (m : ℕ) :
      (ι (E q.1.1) * ι (w q.2.1 q.2.2) * superMonomial (fun i => ι (x i)) q.1.2 *
        η ^ m).coeff (φ p + n • s) = if m = n then A q * c ^ n else 0 := by
    rw [← map_superMonomial ι x, ← map_mul, ← map_mul]
    exact TwistSeries.coeff_unmarked_mul_pow φ π hπ s hind hs hg _ _ η c (hι _) hη p m n
  have hmark (n : ℕ) := twistValue_marked_eq_sum (fun d => ι (E d)) S
    (fun i => ι (x i)) (fun k t => ι (w k t)) i₀ hcomm η hc z (φ p + n • s) n
    (fun q => A q * c ^ n) (hdiag n) F (fun q hq => by rw [show A q = 0 from hF _ hq, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hcut, map_sum]
  simp only [twistValue_eq_sum E' S x w _ p F hF', hE, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [hmark, map_sum]
  refine hasSum_sum fun q hq => ?_
  exact hasSum_marked_index (fun P => S q.2.2 (q.1.1, P)) i₀ (δ q.1.1) c (A q) N
    (hS q.2.2 q.1.1) q.1.2 q.2.1 z M (hM q hq) coord

end HodgeAtoms

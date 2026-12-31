module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_solution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.log_action
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.twist_ray
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.binomial_face
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.ray_log
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Polynomial
namespace HodgeAtoms
variable {G : Type*} [AddCancelCommMonoid G] {T : TwistData G}
    {D I H : Type*} [LinearOrder I] [Ring H] [Algebra ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}
/-- Translate an ordinary factored family on a face by the falling divisor product. -/
theorem exists_factorPair_binomial (h : SolutionData T Hc wt rk E S b deg wD) (u r : I)
    (hu : b u = 1) (hdu : deg u = 0) (hdr : Even (deg r))
    (hSu : ∀ t d (P : I →₀ ℕ) j, ((P u : ℂ) + 1) • S t (d, P + Finsupp.single u 1) j =
      if j = 0 then 0 else S t (d, P) (j - 1))
    (δ : D → ℂ) (N : H →ₗ[ℂ] H)
    (hSr : ∀ t d (P : I →₀ ℕ) j, ((P r : ℂ) + 1) • S t (d, P + Finsupp.single r 1) j =
      δ d • S t (d, P) j + if j = 0 then 0 else N (S t (d, P) (j - 1)))
    (heven : ∀ f : TwistSeries T, (∀ g, f.coeff g ≠ 0 → Even (wt g)) → ∀ s : TwistSeries T,
      s * f = f * s)
    (s : G) (σ : G →+ ℕ) (hσ : σ s = 1)
    (hs : ∀ i : ℕ, i • s ∈ T.K ∧ T.good (i • s))
    (hl : ∀ g, T.sgn s g = 1) (hr : ∀ (i : ℕ) g, T.sgn g (i • s) = 1)
    (hwt : wt s = 0) (hrk : 0 < rk s)
    (κ : G →+ ℤ) (c : ℂ) (hc : c ≠ 0 → deg r = 2)
    (hE : ∀ d, ∃ p ∈ T.K, ∃ a : ℂ, (κ p : ℂ) = δ d * c ∧
       ∀ g, (E d).coeff g = if g = p then a else 0)
    {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hC : ∀ a : ℂ, ι (algebraMap ℂ (LaurentPolynomial R) a) =
      LaurentPolynomial.C (algebraMap ℂ H a))
    (ht : ι (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1))
    (e : LaurentPolynomial R) (A : H) (he : ι e = LaurentPolynomial.C A)
    (hN : ∀ (j : ℕ) x, c^j • (N^j) x = A^j * x)
    {τ : G → H} {v : G → Polynomial H} (hp : FactorPair T Hc wt 1 τ v)
    (hF : ∀ g, σ g ≠ 0 → ∀ p, familyValue T E S b τ v g p = 0) :
    ∃ τ' v', FactorPair T Hc wt 1 τ' v' ∧
    ∀ p ∈ T.K, σ p = 0 → ∀ i : ℕ, T.good (p + i • s) →
    ∀ V : LaurentPolynomial H, (∀ z, familyValue T E S b τ v p z = V.coeff z) →
    ∀ z, familyValue T E S b τ' v' (p + i • s) z =
      (ι (ratInvFact i * LaurentPolynomial.T (-(i : ℤ)) *
        fallingCoeff e ((i : ℤ) - κ p) i) * V).coeff z := by
  have hs1 : s ∈ T.K := by simpa using (hs 1).1
  obtain ⟨Φ,hker,hsrc⟩ := TwistKernel.exists_binomial T s hs1 σ hσ κ hl
    (fun g => by simpa using hr 1 g)
  have shift (p q : G) (hk : Φ.ker p q ≠ 0) :
      p + (σ q - σ p) • s = q := by
    by_contra hn
    exact hk (by rw [hker,ite_eq_right hn])
  obtain ⟨f,f1,fmul,fc⟩ := TwistSeries.exists_ray T s σ hσ hs hr
  let η := f (PowerSeries.log ℂ)
  let a (j k : ℕ) := PowerSeries.coeff k ((PowerSeries.log ℂ)^j)
  have hη (j : ℕ) (g : G) :
      (η^j).coeff g = if g = σ g • s then a j (σ g) else 0 := by
    have hf : η^j = f ((PowerSeries.log ℂ)^j) := by
      induction j with
      | zero => rw [pow_zero,pow_zero,f1]
      | succ j ih => rw [pow_succ,pow_succ,fmul,ih]
    rw [hf,fc]
  have hηc (g : G) (hg : (c • η).coeff g ≠ 0) :
      c ≠ 0 ∧ g = σ g • s ∧ σ g ≠ 0 := by
    rw [TwistSeries.coeff_smul,show η.coeff g = _ from
      (show η.coeff g = if g = σ g • s then a 1 (σ g) else 0 by simpa only [pow_one] using hη 1 g)] at hg
    refine ⟨fun heq => hg (by rw [heq,zero_mul]),?_,?_⟩
    · by_contra hn; exact  hg (by rw [ite_eq_right hn,mul_zero])
    · intro hz
      apply hg
      simp [hz,a]
  have hnov (d : D) (g : G) : (Φ.hom (E d)).coeff g =
      ∑ᶠ j : ℕ, ((j.factorial : ℂ)⁻¹ * δ d ^ j) * (E d * (c • η)^j).coeff g := by
    obtain ⟨p,hp',b',hd,hf⟩ := hE d
    rw [TwistKernel.binomial_log s σ hσ hs1 hr κ Φ hker hsrc (E d) η p hp' b' hf a hη
      (divisorLog_binomial _) g]
    apply finsum_congr
    intro j
    rw [hd,mul_pow,_root_.smul_pow,mul_smul_comm,TwistSeries.coeff_smul]
    ring
  obtain ⟨τ',v',hp',hv⟩ := exists_factorPair_flow h u r hu hdu hdr hSu δ N hSr heven Φ
    (fun p q _ hk => by
      rw [← shift p q hk,map_add,map_nsmul,nsmul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hrk.le))
    (fun p q _ hk => by rw [← shift p q hk,map_add,map_nsmul,hwt,smul_zero,add_zero])
    0 (c • η) 1 (by simp [TwistSeries.coeff_zero])
    (fun g hg => by
      obtain ⟨_,heq,hn⟩ := hηc g hg
      rw [heq,map_nsmul,nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hrk)
    (by simp [TwistSeries.coeff_zero])
    (fun g hg => by
      obtain ⟨hc',heq,_⟩ := hηc g hg
      rw [heq,map_nsmul,hwt,smul_zero,hc hc',sub_self])
    (by simp [TwistSeries.coeff_one]) (by simp [TwistSeries.coeff_one]) hnov hp
  refine ⟨τ',v',hp',?_⟩
  intro p hp0 hz i hg V hV z
  let M := (rk (p+i • s)).toNat + i + 1
  have hi : i < M := by unfold M; omega
  rw [hv _ (T.K.add_mem hp0 (hs i).1) hg z M (by unfold M; omega),
    divisorFalling_action ι hC ht e A he _ i M hi V z,sub_sub_cancel,
    Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,one_mul,
      Nat.cast_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hcj (g : G) : ((c • η)^j).coeff g =
        if g = σ g • s then c^j * a j (σ g) else 0 := by
      rw [_root_.smul_pow,TwistSeries.coeff_smul,hη,mul_ite,mul_zero]
    rw [TwistKernel.binomial_face s σ hσ hs1 hr κ Φ hker hsrc
      (fun q => familyValue T E S b τ v q (z+j)) (fun q hq => hF q hq _)
      _ (fun k => c^j * a j k) hcj p hp0 hz i,← hN]
    apply congrArg (fun y : H => (j.factorial : ℂ)⁻¹ • y)
    rw [← map_smul,Finset.smul_sum]
    simp only [hV,a,smul_smul,mul_left_comm (c^j)]
  · intro j _ hj
    simp [zero_pow hj,TwistSeries.coeff_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim
end HodgeAtoms

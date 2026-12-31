module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.loop_mul
import Mathlib.Tactic
public noncomputable section
open scoped Classical
open Polynomial
namespace HodgeAtoms
variable {G : Type*} [AddCommMonoid G] {T : TwistData G}
    {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}
/-- A central regular scalar series of weight zero acts on factored families
by the ordinary convolution in the loop variable. -/
theorem exists_factorPair_loop_mul (h : SolutionData T Hc wt rk E S b deg wD)
    {c : ℂ} {τ : G → H} {v : G → Polynomial H} (hp : FactorPair T Hc wt c τ v)
    (f : ℕ → TwistSeries T) (hf : ∀ j (t : TwistSeries T), t * f j = f j * t)
    (hf0 : f 0 = 1) (hwt : ∀ j g, (f j).coeff g ≠ 0 → wt g = -2 * j) :
    ∃ v', FactorPair T Hc wt c τ v' ∧
    ∀ g, g ∈ T.K ∧ T.good g → ∀ B : ℕ,
    (∀ p ∈ T.anti g, ∀ j : ℕ, B < j → (f j).coeff p.2 = 0) →
    ∀ n, familyValue T E S b τ v' g n =
      ∑ j ∈ Finset.range (B+1), ∑ p ∈ T.anti g,
        (T.sgn p.1 p.2 * (f j).coeff p.2) • familyValue T E S b τ v p.1 (n-j) := by
  let w (k : ℕ) (i : I) := TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) i
  let W (k : ℕ) (i : I) := ∑ j ∈ Finset.range (k+1), w (k-j) i * f j
  have hW (k : ℕ) (i : I) (g : G) :
      (W k i).coeff g = ∑ j ∈ Finset.range (k+1), (w (k-j) i * f j).coeff g := by
    let ev : TwistSeries T →+ ℂ :=
      ⟨⟨fun t => t.coeff g,TwistSeries.coeff_zero _⟩,fun t u => TwistSeries.coeff_add t u g⟩
    exact map_sum ev _ _
  have hw (k : ℕ) (i : I) (g : G) : (w k i).coeff g = b.repr ((v g).coeff k) i := by
    unfold w
    rw [TwistSeries.ofFun_coeff]
    split
    · rfl
    · rename_i hg
      rw [hp.v_supp g hg,coeff_zero,map_zero,Finsupp.zero_apply]
  have hdeg (k : ℕ) (i : I) (g : G) (hne : (W k i).coeff g ≠ 0) :
      deg i = -wt g - 2 * k := by
    rw [hW] at hne
    obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨p,hp',hw',hf'⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ g hne
    rw [hw] at hw'
    have hd := h.repr_deg _ _ (hp.v_mem p.1 (k-j)) i hw'
    rw [← ((T.mem_anti _ _).mp hp').2.2,map_add,hwt j _ hf']
    rw [Finset.mem_range] at hj
    omega
  let M (g : G) := Finset.univ.sup fun i => (-wt g - deg i).toNat
  let V (g : G) (k : ℕ) := ∑ i, (W k i).coeff g • b i
  let v' (g : G) := ∑ k ∈ Finset.range (M g + 1), Polynomial.monomial k (V g k)
  have hv (g : G) (k : ℕ) : (v' g).coeff k = V g k := by
    unfold v'
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Polynomial.coeff_monomial,hl]
    · intro hn
      rw [Finset.mem_range] at hn
      rw [Polynomial.coeff_monomial,Finsupp.single_eq_same]
      unfold V
      apply Finset.sum_eq_zero
      intro i _
      have hle : (-wt g - deg i).toNat ≤ M g :=
        Finset.le_sup (f := fun i => (-wt g - deg i).toNat) (Finset.mem_univ i)
      have : (W k i).coeff g = 0 := by
        by_contra hne
        have := hdeg k i g hne
        omega
      rw [this,zero_smul]
  have hz (k : ℕ) (i : I) : (W k i).coeff 0 = (w k i).coeff 0 := by
    rw [hW,Finset.sum_eq_single 0]
    · rw [Nat.sub_zero,hf0,mul_one]
    · intro j _ hj
      by_contra hn
      obtain ⟨p,hp',_,hf'⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ _ hn
      obtain ⟨h1,h2,h3⟩ := (T.mem_anti _ _).mp hp'
      have h4 := congrArg rk h3
      rw [map_add,map_zero] at h4
      have h5 := h.rk_nonneg _ h1
      have he : p.2 = 0 := by
        by_contra hne
        have := h.rk_pos _ h2 hne
        omega
      have := hwt j _ hf'
      rw [he,map_zero] at this
      omega
    · simp
  refine ⟨v',⟨hp.tau_mem,?_,hp.tau_supp,?_,hp.tau_zero,?_⟩,?_⟩
  · intro g k
    rw [hv]
    apply Submodule.sum_mem
    intro i _
    by_cases hn : (W k i).coeff g = 0
    · rw [hn,zero_smul]
      exact Submodule.zero_mem _
    · rw [← hdeg k i g hn]
      exact Submodule.smul_mem _ _ (h.b_mem i)
  · intro g hg
    ext k
    rw [hv,coeff_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [TwistSeries.coeff_eq_zero _ g hg,zero_smul]
  · rw [← hp.v_zero]
    ext k
    rw [hv]
    unfold V
    simp_rw [hz,hw]
    exact b.sum_repr _
  · intro g hg B hb n
    have he : (fun k i => TwistSeries.ofFun T fun g => b.repr ((v' g).coeff k) i) = W := by
      funext k i
      apply TwistSeries.ext_of_mem
      intro q hq hq'
      rw [TwistSeries.ofFun_coeff,ite_eq_left ⟨hq,hq'⟩,hv]
      unfold V
      rw [b.repr_sum_self]
    simp only [familyValue_def,he]
    exact twistValue_loop_mul (h.twistFinite τ v hp.tau_zero) S f hf n hg B hb
end HodgeAtoms

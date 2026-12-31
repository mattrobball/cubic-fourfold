module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.binomial_kernel
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

public section
namespace HodgeAtoms
open scoped Classical
variable {G : Type*} [AddCommMonoid G] {T : TwistData G}

/-- Translate a monomial by a series on a ray with an additive coordinate. -/
theorem TwistSeries.coeff_mul_ray (s : G) (σ : G →+ ℕ) (hσ : σ s = 1)
    (hs : s ∈ T.K) (hr : ∀ (i : ℕ) g, T.sgn g (i • s) = 1)
    (f η : TwistSeries T) (p : G) (hp : p ∈ T.K) (c : ℂ) (a : ℕ → ℂ)
    (hf : ∀ g, f.coeff g = if g = p then c else 0)
    (hη : ∀ g, η.coeff g = if g = σ g • s then a (σ g) else 0)
    (g : G) (hg : g ∈ T.K ∧ T.good g) :
    (f * η).coeff g = if p + (σ g - σ p) • s = g then c * a (σ g - σ p) else 0 := by
  let k := σ g - σ p
  have hk : σ (k • s) = k := by rw [map_nsmul,hσ,smul_eq_mul,mul_one]
  have hz (x : G × G) (hx : x ∈ T.anti g) (hne : x ≠ (p,k • s)) :
      T.sgn x.1 x.2 * f.coeff x.1 * η.coeff x.2 = 0 := by
    rw [hf,hη]
    split
    · rename_i he
      split
      · rename_i he'
        have hadd := (T.mem_anti _ _ |>.mp hx).2.2
        have h : k = σ x.2 := by
          unfold k
          rw [← hadd,map_add,he,Nat.add_sub_cancel_left]
        exact (hne (Prod.ext he (by rw [h]; exact he'))).elim
      · rw [mul_zero]
    · rw [mul_zero,zero_mul]
  rw [TwistSeries.coeff_mul _ _ hg]
  by_cases h : p + k • s = g
  · rw [ite_eq_left h,Finset.sum_eq_single (p,k • s)]
    · rw [hf,hη,hk,hr,ite_eq_left rfl,ite_eq_left rfl,one_mul]
    · exact hz
    · exact fun hn => (hn ((T.mem_anti _ _).mpr ⟨hp,T.K.nsmul_mem hs _,h⟩)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x hx
    exact hz x hx fun he => h (by subst x; exact ((T.mem_anti _ _).mp hx).2.2)

/-- On a Novikov monomial the binomial substitution is multiplication
by the exponential of the degree times the logarithmic ray. -/
theorem TwistKernel.binomial_log (s : G) (σ : G →+ ℕ) (hσ : σ s = 1)
    (hs : s ∈ T.K) (hr : ∀ (i : ℕ) g, T.sgn g (i • s) = 1)
    (κ : G →+ ℤ) (Φ : TwistKernel T T)
    (hker : ∀ p q, Φ.ker p q = if p + (σ q - σ p) • s = q then
        ((Ring.choose (κ p) (σ q - σ p) : ℤ) : ℂ) else 0)
    (hsrc : ∀ q, Φ.src q = (T.anti q).image Prod.fst)
    (f η : TwistSeries T) (p : G) (hp : p ∈ T.K) (c : ℂ)
    (hf : ∀ g, f.coeff g = if g = p then c else 0)
    (a : ℕ → ℕ → ℂ)
    (hη : ∀ (i : ℕ) g, (η ^ i).coeff g = if g = σ g • s then a i (σ g) else 0)
    (hlog : ∀ k : ℕ, ((Ring.choose (κ p) k : ℤ) : ℂ) =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * (κ p : ℂ)^i) * a i k) (g : G) :
    (Φ.hom f).coeff g =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * (κ p : ℂ)^i) * (f * η^i).coeff g := by
  by_cases hg : g ∈ T.K ∧ T.good g
  · rw [Φ.hom_coeff f hg,Finset.sum_eq_single p]
    · rw [hf,ite_eq_left rfl,hker]
      simp_rw [TwistSeries.coeff_mul_ray s σ hσ hs hr f _ p hp c _ hf (hη _) g hg]
      split
      · rename_i he
        rw [hlog,finsum_mul]
        apply finsum_congr
        intro i
        ring
      · rename_i he
        simp
    · intro q _ hq
      rw [hf,ite_eq_right hq,mul_zero]
    · intro hn
      rw [hker,ite_eq_right,zero_mul]
      intro h
      apply hn
      rw [hsrc]
      exact Finset.mem_image.mpr ⟨(p,(σ g-σ p) • s),
        (T.mem_anti _ _).mpr ⟨hp,T.K.nsmul_mem hs _,h⟩,rfl⟩
  · simp [TwistSeries.coeff_eq_zero _ g hg]
end HodgeAtoms

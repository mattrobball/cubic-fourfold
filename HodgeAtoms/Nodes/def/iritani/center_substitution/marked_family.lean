module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import Mathlib.Analysis.SpecialFunctions.Exponential
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_sum
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_embedding
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Coeff

public section

open scoped Classical
open Polynomial

namespace HodgeAtoms

variable {G G' I H : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {T : TwistData G} {T' : TwistData G'} [LinearOrder I] [Ring H] [Algebra ℂ H]

/-- In basis coordinates, extending the input and adding a marked basis vector
updates just one variable. -/
theorem marked_family_coordinates (φ : G →+ G') (π : G' → G)
    (hback : ∀ p, φ p ∈ T'.K → T'.good (φ p) → p ∈ T.K ∧ T.good p)
    (ι : TwistSeries T →+* TwistSeries T')
    (hι : ∀ f q, (ι f).coeff q = if φ (π q) = q then f.coeff (π q) else 0)
    (s : G') (c : ℂ) (η : TwistSeries T')
    (hη : ∀ q, η.coeff q = if q = s then c else 0)
    (b : Module.Basis I ℂ H) (i₀ : I) (τ : G → H) (v : G → H[X])
    (τ' : G' → H) (v' : G' → H[X])
    (hτ : ∀ q, τ' q = (if φ (π q) = q then τ (π q) else 0) +
      (if q = s then c • b i₀ else 0))
    (hv : ∀ q, v' q = if φ (π q) = q then v (π q) else 0) :
    let x := fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i
    let w := fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t
    (fun i => TwistSeries.ofFun T' fun q => b.repr (τ' q) i) =
      Function.update (fun i => ι (x i)) i₀ (ι (x i₀) + η) ∧
    (fun k t => TwistSeries.ofFun T' fun q => b.repr ((v' q).coeff k) t) =
      fun k t => ι (w k t) := by
  intro x w
  constructor
  · funext i
    refine TwistSeries.ext_of_mem fun q hq hg => ?_
    have he : (ι (x i)).coeff q = b.repr (if φ (π q) = q then τ (π q) else 0) i := by
      rw [hι]
      by_cases h : φ (π q) = q
      · have ht := hback (π q) (by rwa [h]) (by rwa [h])
        simp only [x, ite_eq_left h, TwistSeries.ofFun_coeff, ite_eq_left ht]
      · simp only [ite_eq_right h, map_zero, Finsupp.zero_apply]
    rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨hq, hg⟩, hτ, map_add, Finsupp.add_apply, ← he]
    by_cases hi : i = i₀
    · subst i
      rw [Function.update_self, TwistSeries.coeff_add, hη]
      by_cases h : q = s
      · simp only [ite_eq_left h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · simp only [ite_eq_right h, map_zero, Finsupp.zero_apply]
    · rw [Function.update_of_ne hi]
      split <;> simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hi, smul_zero, map_zero, Finsupp.zero_apply, add_zero]
  · funext k t
    refine TwistSeries.ext_of_mem fun q hq hg => ?_
    rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨hq, hg⟩, hv, hι]
    by_cases h : φ (π q) = q
    · have ht := hback (π q) (by rwa [h]) (by rwa [h])
      simp only [w, ite_eq_left h, TwistSeries.ofFun_coeff, ite_eq_left ht]
    · simp only [ite_eq_right h, coeff_zero, map_zero, Finsupp.zero_apply]

/-- Sum the marks of a divisor shift of a polynomial input. The result has the
exponential Novikov character and the exponential of the divisor divided by z. -/
theorem hasSum_familyValue_markedShift {D : Type*} [AddCommMonoid D] [Fintype I]
    (φ : G →+ G') (π : G' → G) (hπ : ∀ p, π (φ p) = p)
    (hK : ∀ p, φ p ∈ T'.K ↔ p ∈ T.K)
    (hgood : ∀ p, T'.good (φ p) ↔ T.good p)
    (hsgn : ∀ p q, T'.sgn (φ p) (φ q) = T.sgn p q)
    (s : G') (hs : s ∈ T'.K ∧ T'.good s)
    (hind : ∀ p q : G, ∀ m n : ℕ, φ p + m • s = φ q + n • s → p = q ∧ m = n)
    (hsr : ∀ q, T'.sgn q s = 1) (hsl : ∀ q, T'.sgn s q = 1)
    (hg : ∀ q, T'.good q → T'.good (q + s))
    (E : D → TwistSeries T) (E' : D → TwistSeries T')
    (hE : ∀ d q, (E' d).coeff q = if φ (π q) = q then (E d).coeff (π q) else 0)
    (S : I → D × (I →₀ ℕ) → ℕ → H) (b : Module.Basis I ℂ H)
    {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ} {deg : I → ℤ} {wD : D → ℤ}
    (hdata : SolutionData T Hc wt rk E S b deg wD)
    (i₀ : I) (c : ℂ) (δ : D → ℂ)
    (hS : ∀ t d (P : I →₀ ℕ) j, ((P i₀ : ℂ) + 1) • S t (d, P + Finsupp.single i₀ 1) j =
      δ d • S t (d, P) j + if j = 0 then 0 else b i₀ * S t (d, P) (j - 1))
    (τ : G → H) (v : G → H[X]) (h0 : τ 0 = 0)
    (hx : let x := fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i
          ∀ i, x i * x i₀ = x i₀ * x i)
    (τ' : G' → H) (v' : G' → H[X])
    (hτ : ∀ q, τ' q = (if φ (π q) = q then τ (π q) else 0) +
      (if q = s then c • b i₀ else 0))
    (hv : ∀ q, v' q = if φ (π q) = q then v (π q) else 0)
    (p : G) (z : ℤ) (coord : H →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => coord (familyValue T' E' S b τ' v' (φ p + n • s) z))
      (coord (∑ᶠ j : ℕ, ((j.factorial : ℂ)⁻¹ • (c • b i₀) ^ j) *
        familyValue T (fun d => Complex.exp (c * δ d) • E d) S b τ v p (z + j))) := by
  obtain ⟨ι, hι⟩ := exists_unmarked_hom (T := T) (T' := T') φ π hπ
    (fun p hp => (hK p).mpr hp) (fun p _ => hgood p) hsgn
  let η := TwistSeries.ofFun T' fun q => if q = s then c else 0
  have hη (q : G') : η.coeff q = if q = s then c else 0 := by
    unfold η
    rw [TwistSeries.ofFun_coeff]
    by_cases h : q = s
    · subst q
      rw [ite_eq_left hs]
    · rw [ite_eq_right h, ite_self]
  have hc (f : TwistSeries T') : f * η = η * f := by
    suffices f * η = (1 : ℂ) • (η * f) by rwa [one_smul] at this
    refine TwistSeries.mul_eq_smul_mul _ _ _ fun a q _ hq _ => ?_
    have he : q = s := by
      by_contra hn
      exact hq ((hη _).trans (ite_eq_right hn))
    rw [he, hsr, hsl, one_mul]
  have hE' : E' = fun d => ι (E d) := by
    funext d
    exact TwistSeries.ext_of_mem fun q _ _ => (hE d q).trans (hι _ q).symm
  obtain ⟨ht, hw⟩ := marked_family_coordinates φ π
    (fun p hp gp => ⟨(hK p).mp hp, (hgood p).mp gp⟩) ι hι s c η hη b i₀ τ v τ' v' hτ hv
  have h := hasSum_twistValue_marked φ π hπ s hind hsr hg ι hι E S _ _
    (hdata.twistFinite τ v h0) i₀ hx η hc c hη δ (LinearMap.mulLeft ℂ (b i₀)) hS p z coord
  simp only [familyValue_def, ht, hw, hE']
  simpa only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_pow,
    smul_mul_assoc, smul_smul, div_eq_inv_mul] using h

end HodgeAtoms

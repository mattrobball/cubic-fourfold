module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_solution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.log_action
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_lift
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.scalar_pair
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.binomial_flow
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
/-- Taylor recurrence with a factored initial face and divisor-transform diagonal. -/
theorem exists_divisorTaylorSeed (h : SolutionData T Hc wt rk E S b deg wD) (u r : I)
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
    (hF : ∀ g, σ g ≠ 0 → ∀ p, familyValue T E S b τ v g p = 0) 
    (t : ℕ → G) (ht0 : t 0 = 0) (htK : ∀ j, t j ∈ T.K ∧ T.good (t j))
    (htl : ∀ j g, T.sgn (t j) g = 1) (htr : ∀ j g, T.sgn g (t j) = 1)
    (htw : ∀ j, wt (t j) = -2 * j) (x : G →+ ℤ)
    (hx : ∀ g ∈ T.K, 0 ≤ x g) (hxt : ∀ j, x (t j) = j)
    (hσt : ∀ j, σ (t j) = 0)
    (htj : ∀ j : ℕ, ι (LaurentPolynomial.T j) = LaurentPolynomial.T j)
    {P : Type*} (V : P → LaurentSeries (LaurentPolynomial H))
    (lo : P → ℤ) (ok : P → Prop) (hV : ∀ p, ok p → ∀ j < lo p, (V p).coeff j = 0)
    (a : G → P) (β : G → ℕ) (U : G → ℕ → G) (D' : G → G)
    (hU : ∀ g k, a (U g k) = a g ∧ x (U g k) = x g ∧
      σ (U g k) = σ g + k ∧ β (U g k) = β g)
    (hD : ∀ g, a (D' g) = a g ∧ x (D' g) = x g ∧ σ (D' g) = σ g ∧ β (D' g) = β g + 1)
    (had : ∀ g, (g ∈ T.K ∧ T.good g) ↔ ok (a g) ∧ (σ g : ℤ) + 2 * β g ≤ x g)
    (hsplit : ∀ g, g ∈ T.K ∧ T.good g → β g = 0 →
      ∃ p, p + σ g • s = g ∧ σ p = 0 ∧ p ∈ T.K ∧ x p = x g - σ g ∧
        κ p = -(x p + lo (a g)) ∧
        ∀ j : ℕ, (j : ℤ) ≤ x p → ∃ q, q + t j = p ∧ a q = a g ∧ σ q = 0 ∧ β q = 0)
    (hin : ∀ q, ok (a q) → σ q = 0 → β q = 0 → 0 ≤ x q → ∀ z,
      familyValue T E S b τ v q z = ((V (a q)).coeff (x q + lo (a q))).coeff z) :
    ∃ W : G → ℤ → H,
      (∀ g, ¬(g ∈ T.K ∧ T.good g) → ∀ z, W g z = 0) ∧
      (∀ g z, ((β g : ℂ) + 1) • W (D' g) (z-1) =
        ∑ k ∈ Finset.Icc 2 (x g).toNat, (((σ g+k).choose k : ℕ) : ℂ) •
          W (U g k) (z-k)) ∧
      (∃ τ' v', FactorPair T Hc wt 1 τ' v' ∧
        ∀ g, β g = 0 → ∀ z, familyValue T E S b τ' v' g z = W g z) ∧
      ∀ p, ok p → ∀ (n : ℤ) (f : ℕ → G), (∀ j, a (f j) = p ∧ x (f j) = n + j ∧
          σ (f j) = 0 ∧ β (f j) = j) → ∀ z,
        ((divisorTransform (ι e) ((scalarDelSeries e).map ι * V p)).coeff (n + lo p)).coeff z =
          ∑ j ∈ Finset.range (n.toNat+1), W (f j) z := by
  have hQ (q : ℚ) : ι (algebraMap ℚ (LaurentPolynomial R) q) =
      LaurentPolynomial.C (algebraMap ℂ H (q : ℂ)) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (LaurentPolynomial R),hC]
    rfl
  obtain ⟨v₀,hp₀,hF₀,hv₀⟩ := exists_factorPair_scalarDel h hp t ht0 htK htl htr htw
    x hx hxt σ hσt hF ι hQ htj
  obtain ⟨τ',v',hp',hv'⟩ := exists_factorPair_binomial h u r hu hdu hdr hSu δ N hSr
    heven s σ hσ hs hl hr hwt hrk κ c hc hE ι hC ht e A he hN hp₀ hF₀
  obtain ⟨W,hw,hw',hb,hd⟩ := exists_divisorTaylorLift ι (by simpa using htj 1) e V lo ok
    hV a x σ β U D' hU hD
  have hsupp (g : G) (hn : ¬(g ∈ T.K ∧ T.good g)) := hw g (mt (had g).mpr hn)
  refine ⟨W,hsupp,hw',⟨τ',v',hp',?_⟩,hd⟩
  intro g hg z
  by_cases hgood : g ∈ T.K ∧ T.good g
  · have hok := ((had g).mp hgood).1
    obtain ⟨p,heq,hσp,hpK,hxp,hκ,hy⟩ := hsplit g hgood hg
    have hgood' : T.good (p + σ g • s) := heq.symm ▸ hgood.2
    have hval := hv₀ p ⟨hpK,T.good_left _ _ hgood'⟩ (lo (a g)) (V (a g)).coeff
      (by
        intro j hj q hq k
        obtain ⟨q',hq',ha,hσq,hβ⟩ := hy j hj
        have hqq := add_right_cancel (hq.trans hq'.symm)
        subst q'
        have hh := congrArg x hq
        rw [map_add,hxt] at hh
        rw [hin q (ha.symm ▸ hok) hσq hβ (by omega),ha]
        rw [show x q + lo (a g) = x p + lo (a g) - j by omega])
      (fun j hj => (hy j hj).imp fun _ h => h.1)
    have hres := hv' p hpK hσp (σ g) hgood' _ hval z
    rw [heq,show (σ g : ℤ) - κ p = x g + lo (a g) by omega,
      show x p + lo (a g) = x g + lo (a g) - σ g by omega] at hres
    exact hres.trans (hb g hok hg z).symm
  rw [familyValue_eq_zero E S b τ' v' g hgood,hsupp g hgood]
end HodgeAtoms

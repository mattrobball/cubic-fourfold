module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_family
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_coeff
import Mathlib.Tactic
public section
namespace HodgeAtoms
open scoped Classical
/-- Lift the Taylor family to exponents carrying two marked letters.
Only the original exponent determines the input series and its offset. -/
theorem exists_divisorTaylorLift {G P R H : Type*} [CommRing R] [Algebra ℚ R]
    [Ring H] [Algebra ℂ H]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hz : ι (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)
    (e : LaurentPolynomial R) (V : P → LaurentSeries (LaurentPolynomial H))
    (lo : P → ℤ) (ok : P → Prop) (hV : ∀ p, ok p → ∀ j < lo p, (V p).coeff j = 0)
    (a : G → P) (x : G → ℤ) (s b : G → ℕ) (U : G → ℕ → G) (D : G → G)
    (hU : ∀ g k, a (U g k) = a g ∧ x (U g k) = x g ∧
      s (U g k) = s g + k ∧ b (U g k) = b g)
    (hD : ∀ g, a (D g) = a g ∧ x (D g) = x g ∧ s (D g) = s g ∧ b (D g) = b g + 1) :
    ∃ W : G → ℤ → H,
      (∀ g, ¬(ok (a g) ∧ (s g : ℤ) + 2 * b g ≤ x g) → ∀ z, W g z = 0) ∧
      (∀ g z, ((b g : ℂ) + 1) • W (D g) (z-1) =
        ∑ k ∈ Finset.Icc 2 (x g).toNat, (((s g+k).choose k : ℕ) : ℂ) •
          W (U g k) (z-k)) ∧
      (∀ g, ok (a g) → b g = 0 → ∀ z, W g z =
        (ι (ratInvFact (s g) * LaurentPolynomial.T (-(s g : ℤ)) *
            fallingCoeff e (x g + lo (a g)) (s g)) *
          ∑ j ∈ Finset.Icc (lo (a g)) (x g + lo (a g) - s g),
            ι ((scalarDelSeries 0).coeff (x g + lo (a g) - s g - j)) *
              (V (a g)).coeff j).coeff z) ∧
      ∀ p, ok p → ∀ (n : ℤ) (f : ℕ → G), (∀ j, a (f j) = p ∧ x (f j) = n + j ∧
          s (f j) = 0 ∧ b (f j) = j) → ∀ z,
        ((divisorTransform (ι e) ((scalarDelSeries e).map ι * V p)).coeff (n + lo p)).coeff z =
          ∑ j ∈ Finset.range (n.toNat+1), W (f j) z := by
  choose F hs hbase hstep hdiag using fun p : {p // ok p} =>
    exists_divisorTaylorFamily ι hz e (V p) (lo p) (hV p p.property)
  let W (g : G) (z : ℤ) := if h : ok (a g) then
    (F ⟨a g,h⟩ (x g + lo (a g)) (s g) (b g)).coeff z else 0
  refine ⟨W,?_,?_,?_,?_⟩
  · intro g hn z
    unfold W
    split
    · rename_i h
      have := mt (And.intro h) hn
      rw [hs _ _ _ _ (by dsimp; omega)]
      rfl
    · rfl
  · intro g z
    obtain ⟨hd1,hd2,hd3,hd4⟩ := hD g
    simp only [W,hd1,hd2,hd3,hd4,fun k => (hU g k).1,fun k => (hU g k).2.1,
      fun k => (hU g k).2.2.1,fun k => (hU g k).2.2.2]
    by_cases h : ok (a g)
    · simp only [dite_eq_left h]
      exact divisorTaylorFamily_coeff (F ⟨a g,h⟩ (x g + lo (a g))) (s g) (b g) (x g).toNat
        (hstep _ _ _ _ _ (by dsimp; omega)) z
    · simp [h]
  · intro g hg hb z
    unfold W
    rw [dite_eq_left hg,hb,hbase]
  · intro p hp n f hf z
    rw [hdiag ⟨p,hp⟩ _ n.toNat (by dsimp; omega),
      AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨ha,hx,hs',hb⟩ := hf j
    simp only [W,ha,hx,hs',hb,dite_eq_left hp,add_right_comm n (j : ℤ) (lo p)]
end HodgeAtoms

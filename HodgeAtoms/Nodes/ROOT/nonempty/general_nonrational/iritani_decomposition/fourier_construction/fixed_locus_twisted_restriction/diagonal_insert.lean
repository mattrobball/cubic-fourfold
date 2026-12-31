module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.even_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
set_option quotPrecheck false in
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom

/-- The diagonal formula applies at an interior slot. The prefix may be
inhomogeneous. Whenever the head test contributes, its parity agrees with
that of the dual insertion, so the twists of the prefix cancel. -/
theorem bigJFixed_diagonal_insert (B : FppfSliceStack S) :
    let X := StackOver.ofSlice B.val B.property.1 B.property.2
    ∀ (dm : IsSeparatedDMFiniteType X) (proper : dmFiniteTypeProperStacks.IsProperStack X)
      {U : Over (AlgSpace.ofScheme.obj S)} (pi : StackOver.Hom X (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack X dm.1 dm.2.1 dm.2.2 U.left pi.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (x : LocalizedEquivariantChow (trivialEquivariantDMStack B dm 1)),
    let K := complexAlgebraicSpaceRealization.obj U
    let head := bigJFixed_componentScalar K (localizedTrivialActionBettiCycleClass 1 B dm proper pi hc coeff x)
    ∀ (H D R : TopCat.{0}) {I : Type} [Fintype I] (deg : I → ℕ) (d : ℕ)
      (A : Poly(K)) (A' : Poly(H)) (φ : I → Poly(K)) (dual : I → Poly(D))
      (F : Poly(R) →+* Poly(H)) (G : Poly(R) →+* Poly(D))
      (eval : Poly(H) → Laur) (tail : Poly(D) → Laur),
    A.map θ(K) = (-1 : ℂ)^d • A →
    A'.map θ(H) = (-1 : ℂ)^d • A' →
    (∀ i, (φ i).map θ(K) = (-1 : ℂ)^deg i • φ i) →
    (∀ i, (dual i).map θ(D) = (-1 : ℂ)^deg i • dual i) →
    (∀ p, F (p.map θ(R)) = (F p).map θ(H)) →
    (∀ p, G (p.map θ(R)) = (G p).map θ(D)) →
    (∀ p, eval (A' * F p) =
      ∑ i, ((-1 : ℤ)^deg i) • (head (A * φ i) * tail (dual i * G p))) →
    ∀ p q, eval (F p * A' * F q) =
      ∑ i, ((-1 : ℤ)^deg i) • (head (A * φ i) * tail (G p * dual i * G q)) := by
  intro X dm proper U pi hc coeff x K head H D R I _ deg d A A' φ dual F G eval tail
    ha ha' hφ hd hf hg diag p q
  let twist := if Even d then p else p.map θ(R)
  have move (Z : TopCat.{0}) (J : Poly(R) →+* Poly(Z)) (a : Poly(Z))
      (hj : ∀ p, J (p.map θ(R)) = (J p).map θ(Z))
      (h : a.map θ(Z) = (-1 : ℂ)^d • a) :
      J p * a * J q = a * J (twist * q) := by
    rw [map_mul, ← mul_assoc, bigJFixed_polynomial_comm Z a (J twist) d h]
    by_cases he : Even d
    · simp only [twist, ite_eq_left he]
    · have hinv : (p.map θ(R)).map θ(R) = p := by
        rw [Polynomial.map_map]
        have id : (θ(R)).comp θ(R) = RingHom.id _ := by
          apply RingHom.ext
          intro z
          change ordinaryCohomologyParity R (ordinaryCohomologyParity R z) = z
          induction z using DirectSum.induction_on with
          | zero => simp
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | of n a =>
            rw [ordinaryCohomologyParity_of, map_smul, ordinaryCohomologyParity_of]
            rcases Nat.even_or_odd n with hn | hn
            · rw [hn.neg_one_pow, one_smul, one_smul]
            · rw [hn.neg_one_pow, neg_one_smul, neg_one_smul, neg_neg]
        rw [id, Polynomial.map_id]
      simp only [twist, ite_eq_right he, ← hj, hinv]
  rw [move H F A' hf ha', diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd (d + deg i) with h | h
  · have he : (-1 : ℂ)^deg i = (-1 : ℂ)^d := by
      rcases Nat.even_or_odd d with h₁ | h₁ <;> rcases Nat.even_or_odd (deg i) with h₂ | h₂
      · rw [h₁.neg_one_pow,h₂.neg_one_pow]
      · exact absurd h (Nat.not_even_iff_odd.mpr (h₁.add_odd h₂))
      · exact absurd h (Nat.not_even_iff_odd.mpr (h₁.add_even h₂))
      · rw [h₁.neg_one_pow,h₂.neg_one_pow]
    rw [move D G (dual i) hg ((hd i).trans (by rw [he]))]
  · have he := bigJFixed_even_test B dm proper pi hc coeff x (A * φ i)
    change head ((A * φ i).map θ(K)) = head (A * φ i) at he
    rw [Polynomial.map_mul, ha, hφ, smul_mul_assoc, mul_smul_comm, ← mul_smul,
      ← pow_add, h.neg_one_pow, neg_one_smul] at he
    have add : ∀ a b, head (a+b) = head a + head b := (bigJFixed_component_polynomial K _).1
    have z : head 0 = 0 := by simpa using (add 0 0).symm
    have hz := add (-(A * φ i)) (A * φ i)
    rw [neg_add_cancel, z, he] at hz
    have hn : head (A * φ i) = 0 := by
      have eq : (2 : ℂ) • head (A * φ i) = 0 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, ← hz]
      exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
    rw [hn, zero_mul, zero_mul]

end HodgeAtoms

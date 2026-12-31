module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_parity
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

/-- Moving a polynomial of pure parity through an arbitrary prefix twists
that prefix by cohomological parity precisely in the odd case. -/
theorem bigJFixed_polynomial_comm (F : Type) [TopologicalSpace F]
    (p q : Polynomial (OrdinaryCohomologyRing F ℂ)) (d : ℕ)
    (hp : p.map (ordinaryCohomologyParity F).toRingEquiv.toRingHom = (-1 : ℂ)^d • p) :
    p * q = (if Even d then q else q.map (ordinaryCohomologyParity F).toRingEquiv.toRingHom) * p := by
  let θ := ordinaryCohomologyParity F
  have aux (x : OrdinaryCohomologyRing F ℂ) (hx : θ x = (-1 : ℂ)^d • x)
      (y : OrdinaryCohomologyRing F ℂ) : x * y = (if Even d then y else θ y) * x := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, ha, hb, map_add]
      split <;> rw [add_mul]
    | of j b =>
      dsimp only [θ]
      rw [ordinaryCohomologyParity_of]
      rcases Nat.even_or_odd j with hj | hj
      · rw [hj.neg_one_pow, one_smul, ite_self]
        exact (ordinaryCohomologyRing_commute_of_even F hj b x).eq
      rw [hj.neg_one_pow, neg_one_smul]
      let y := DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n : Type)) j b
      have cross (u : OrdinaryCohomologyRing F ℂ) : u * y = y * θ u := by
        induction u using DirectSum.induction_on with
        | zero => simp
        | add a c ha hc => rw [add_mul, map_add, mul_add, ha, hc]
        | of i a =>
          have hc := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℂ)
            (TopCat.of F) ℂ (μ := (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom)
            (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
              Category.comp_id]) (p := i) (q := j) (n := i+j) rfl a b
          dsimp only [θ, y]
          rw [ordinaryCohomologyParity_of, mul_smul_comm,
            ordinaryCohomologyRing_of_mul_of F rfl a b,
            ordinaryCohomologyRing_of_mul_of F (Nat.add_comm j i) b a]
          erw [hc]
          rcases Nat.even_or_odd i with hi | hi
          · rw [hi.neg_one_pow, (hi.mul_right j).neg_one_pow, one_smul, one_zsmul]
            rfl
          · rw [hi.neg_one_pow, (hi.mul hj).neg_one_pow, neg_one_smul, neg_one_zsmul, map_neg, neg_neg]
            rfl
      change x * y = (if Even d then y else -y) * x
      rw [cross, hx]
      rcases Nat.even_or_odd d with hd | hd
      · rw [ite_eq_left hd, hd.neg_one_pow, one_smul]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hd), hd.neg_one_pow, neg_one_smul]
        exact (mul_neg y x).trans (neg_mul y x).symm
  ext n : 2
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Eq.trans ?_ Finset.Nat.sum_antidiagonal_swap
  refine Finset.sum_congr rfl fun ij _ => ?_
  have hx := congrArg (fun z : Polynomial (OrdinaryCohomologyRing F ℂ) => z.coeff ij.1) hp
  rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply] at hx
  rw [aux _ hx]
  split <;> simp [θ]

end HodgeAtoms

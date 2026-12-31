module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.singleton
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
namespace HodgeAtoms.QRR

/-- The exponential of a list sum of commuting nilpotents is the ordered
product of their exponentials. -/
theorem exp_list_of_central {A I : Type} [Ring A] [Module ℚ A]
    (P : I → A) (hn : ∀ i, IsNilpotent (P i)) (hc : ∀ i j, Commute (P i) (P j))
    (l : List I) :
    IsNilpotent (l.map P).sum ∧
      IsNilpotent.exp (l.map P).sum = (l.map fun i => IsNilpotent.exp (P i)).prod := by
  induction l with
  | nil => simp [IsNilpotent.zero, IsNilpotent.exp_zero]
  | cons i l ih =>
    have he : Commute (P i) (l.map P).sum := by
      refine Commute.list_sum_right _ _ fun x hx => ?_
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact hc i j
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact ⟨he.isNilpotent_add (hn i) ih.1,
      (IsNilpotent.exp_add_of_commute he (hn i) ih.1).trans (congrArg _ ih.2)⟩

/-- The normalized inverse twist factors over the sorted weights. -/
theorem twistCohomologyClass_neg_product (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    twistCohomologyClass F hW V (-1) =
      (((Finset.univ : Finset W).sort (· ≤ ·)).map fun a : W =>
        twistCohomologyClass F (W := {(a : ℤ)})
          (by simpa using (show (0 : ℤ) ≠ a from fun h => hW (h.symm ▸ a.2)))
          (fun _ => V a) (-1)).prod := by
  let _ : Module ℚ (Polynomial (CohomologyRing F)) := Module.compHom _ (algebraMap ℚ ℂ)
  have hx {S : Finset ℤ} (hS : 0 ∉ S) (U : S → FiniteLocallyFreeSheaf F.scheme) :
      twistCohomologyClass F hS U (-1) = IsNilpotent.exp (-twistExponent F U) := by
    have hz : (-twistExponent F U) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
      rw [← neg_one_zsmul, smul_pow, twistExponent_pow_eq_zero, smul_zero]
    rw [twistCohomologyClass_eq_sum, neg_one_smul, exp_eq_complex_sum hz]
  let P := fun a : W => -twistExponent F (W := {(a : ℤ)}) (fun _ => V a)
  have hn (a : W) : IsNilpotent (P a) := by
    refine ⟨TopologicalSpace.dim F.over.left + 1, ?_⟩
    dsimp only [P]
    rw [← neg_one_zsmul, smul_pow, twistExponent_pow_eq_zero, smul_zero]
  have hc (a b : W) : Commute (P a) (P b) := by
    show P a * P b = P b * P a
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap
      (f := fun z => (P b).coeff z.1 * (P a).coeff z.2))
    refine Finset.sum_congr rfl fun z _ => ?_
    have hmem : (P b).coeff z.2 ∈ DirectSum.summand ℂ (cohomologyPart F) (2*z.2) := by
      dsimp only [P]
      rw [Polynomial.coeff_neg]
      exact Submodule.neg_mem _ (twistExponent_coeff_mem F _ _)
    rw [DirectSum.summand_def] at hmem
    obtain ⟨v,hv⟩ := hmem
    change (P a).coeff z.1 * (P b).coeff z.2 = (P b).coeff z.2 * (P a).coeff z.1
    rw [← hv]
    exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over) (even_two_mul z.2)
      v ((P a).coeff z.1)).eq
  have he : -twistExponent F V = ∑ a, P a := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    have hne (a : W) : (a : ℤ) ≠ 0 := fun h => hW (h ▸ a.2)
    have hpa (a : W) : (P a).coeff k =
        -(twistParameter a k • bundleChernCharacter F (V a) k) := by
      dsimp only [P]
      rw [Polynomial.coeff_neg, twistExponent_singleton_coeff F _ (hne a)]
    simp only [hpa, Finset.sum_neg_distrib]
    by_cases hk : k ≤ TopologicalSpace.dim F.over.left
    · rw [twistExponent_coeff_le F V hW k hk]
    · rw [cohomology_eq_zero F (2*k) (by omega) _ (twistExponent_coeff_mem F V k)]
      rw [Finset.sum_eq_zero]
      exact fun a _ => by rw [cohomology_eq_zero F (2*k) (by omega) _
        (bundleChernCharacter_mem F (V a) k), smul_zero]
  let l := (Finset.univ : Finset W).sort (· ≤ ·)
  have hl : (l.map P).sum = ∑ a, P a := by
    dsimp only [l]
    rw [← List.sum_toFinset P (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rw [hx, he, ← hl, (exp_list_of_central P hn hc l).2]
  exact congrArg List.prod (List.map_congr_left fun a _ => (hx _ _).symm)

end HodgeAtoms.QRR

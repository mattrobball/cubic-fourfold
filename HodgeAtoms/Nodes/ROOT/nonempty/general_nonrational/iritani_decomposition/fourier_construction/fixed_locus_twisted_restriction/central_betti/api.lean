module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.api
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open QRR Stack

open AlgebraicTopology.Singular
local notation "Laur" => LaurentPolynomial ℂ

/-- The Laurent-weighted total Betti class of the twisted evaluation cycles
pairs with the ordered constant insertions to give the fixed-class correlator. -/
theorem bigJFixed_central_betti (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin n → CohomologyRing F) (k : Fin n → ℕ) :
    let P := schemePower F.over n
    let h := schemePower_projective_integral F n
    letI : AlgebraicGeometry.IsIntegral P.left := h.1
    letI : IsLocallyNoetherian P.left := h.2.1
    letI : IsProjective P.hom := h.2.2.1
    letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
    letI : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) := h.2.2.2.1
    let M := TopCat.of (ComplexPoint P)
    let m := gwVirtualDimension F n β - ∑ i, (k i : ℤ)
    let lift := DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1)
    let rank := ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F n β (V α)))
    let z := rank • ∑ j ∈ Finset.range (m.toNat + 1), (LaurentPolynomial.T (-(j : ℤ)) : Laur) •
      lift (projectiveCycleClassTotal P (m - (j : ℤ)) (qrrTwistedEvaluationCycle F W hW V n β k j))
    bigJFixed_componentScalar M z (List.ofFn fun i =>
      Polynomial.C (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over n i).hom (a i))).prod =
      eulerTwistedCorrelatorFixedClass F hW V n β a k := by
  intro P h M m lift rank z
  let : AlgebraicGeometry.IsIntegral P.left := h.1
  let : IsLocallyNoetherian P.left := h.2.1
  let : IsProjective P.hom := h.2.2.1
  let : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
  let : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) := h.2.2.2.1
  let test := totalMixedKroneckerPairing ℂ M (externalCupProduct ℂ n (schemePowerProjTop F.over n) a)
  rw [eulerTwistedCorrelatorFixedClass_def]
  have he : (qrrTwistedCorrelator F W hW V n k).1 β a =
      ∑ j ∈ Finset.range ((gwVirtualDimension F n β - ∑ i, (k i : ℤ)).toNat + 1),
        Polynomial.monomial j (test (projectiveCycleClassTotal P
          (gwVirtualDimension F n β - ∑ i, (k i : ℤ) - (j : ℤ))
          (qrrTwistedEvaluationCycle F W hW V n β k j))) := by
    simp only [qrrTwistedCorrelator, LinearMap.compMultilinearMap_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.applyₗ'_apply_apply, test, M, P]
  rw [he, polyInvLambdaToLaurent_def]
  let y := externalCupProduct ℂ n (schemePowerProjTop F.over n) a
  have ey : (List.ofFn fun i =>
      Polynomial.C (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over n i).hom (a i))).prod =
      Polynomial.monomial 0 y := by
    unfold y
    rw [externalCupProduct_eq_list_prod, Polynomial.monomial_zero_left, map_list_prod, List.map_ofFn]
    rfl
  rw [ey]
  obtain ⟨L,hL⟩ := bigJFixed_component_linear M (Polynomial.monomial 0 y)
  unfold z
  rw [← hL, map_smul, map_sum, smul_eq_mul, map_sum]
  apply congrArg (rank * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, hL, bigJFixed_componentMonomial, Polynomial.aeval_monomial,
    LaurentPolynomial.T_pow]
  rw [Nat.cast_zero, LaurentPolynomial.T_zero, mul_one, mul_neg_one, mul_comm,
    LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self_apply]

end HodgeAtoms

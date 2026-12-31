module
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_chern_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.coarse_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.component_shift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.cap_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.betti_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


theorem bigJFixed_euler_weight_factor (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (StackOver.ofSlice H.val H.property.1 H.property.2))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (hχ : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1) :
    let Fc := trivialEquivariantDMStack H hH 1
    let G := Fc.toStackOver
    ∀ (ddesc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) H H
        (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) ddesc)
      (B : Wt → StackFiniteLocallyFreeModule G.X),
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G hH.1 hH.2.1 hH.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        ∀ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
    (∀ (j : Wt) (i : ℕ) (hi : i ≤ (V j).rank (genericPoint F.scheme)) (zz : LocalizedEquivariantChow Fc)
      (s : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) zz))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))).coeff k =
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff zz)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
                ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                  ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))).coeff k) →
    ∀ l : ℤ,
  let eFact : Wt → Polynomial (CohomologyRing F) := fun j =>
    ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
      Polynomial.C ((((j : ℤ) : ℂ) ^ ((V j).rank (genericPoint F.scheme) - i)) •
        (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
          ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
            ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
              OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
        Polynomial.X ^ ((V j).rank (genericPoint F.scheme) - i)
  ∀ (j : Wt) (z : LocalizedEquivariantChow Fc) (qq : Polynomial (CohomologyRing F)),
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (characterWeightEulerFactor Fc
            (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T H ddesc hdesc).left (B j))
            ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ)) z))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf qq)))).coeff l =
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff z)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (qq * eFact j))))).coeff l := by
  intro Fc G ddesc hdesc B proper U π hc A rsec hrsec hchern l eFact
  letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  have hcoeffgen : ∀ (j : Wt),
      coeff (algebraMap (EquivariantChowCoefficients.{0} 1)
        (Localization (equivariantChowDenominators.{0} 1))
        (equivariantChowCharacterGenerator ((j : ℤ) • χ))) =
        LaurentPolynomial.C ((j : ℤ) : ℂ) * LaurentPolynomial.T 1 := by
    intro j
    have hgen : equivariantChowCharacterGenerator ((j : ℤ) • χ) =
        (((j : ℤ) : ℚ)) • equivariantChowCharacterGenerator χ := by
      rw [equivariantChowCharacterGenerator_eq, equivariantChowCharacterGenerator_eq,
        ← map_smul]
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hgen]
    simp [Algebra.smul_def, map_mul, hχ]
  have hcapwpow : ∀ (j : Wt) (n : ℕ) (z : LocalizedEquivariantChow Fc),
      localizedEquivariantChowCap Fc
          ((equivariantChowCoefficientMap Fc
            (equivariantChowCharacterGenerator ((j : ℤ) • χ))) ^ n) z =
        (algebraMap (EquivariantChowCoefficients.{0} 1)
          (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator ((j : ℤ) • χ))) ^ n • z := by
    intro j n
    induction n with
    | zero =>
      intro z
      simp [localizedEquivariantChowCap_one]
    | succ n ih =>
      intro z
      rw [pow_succ, Stack.localizedEquivariantChowCap_mul, mul_apply_eq_comp,
        Stack.localizedEquivariantChowCap_coefficientMap, ih, smul_smul, ← pow_succ]
  have hpol : ∀ (j : Wt) (qq : Polynomial (CohomologyRing F)),
      (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) rsec hrsec
          (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (qq * eFact j))) =
      ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
        ((((j : ℤ) : ℂ) ^ ((V j).rank (genericPoint F.scheme) - i)) •
          (((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) rsec hrsec
              (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
                (qq * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
                  ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                    ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                    OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))) *
            Polynomial.X ^ ((V j).rank (genericPoint F.scheme) - i)) := by
    intro j qq
    have hx : (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) rsec hrsec
          (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf Polynomial.X)) =
        Polynomial.X := by
      apply (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm_apply_eq.mpr
      rw [show borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf Polynomial.X = _
          from (borelTrivialActionPolynomialEquiv_spec _ tf).2,
        show borelTrivialActionPolynomialEquiv A (fun _ _ => rfl) Polynomial.X = _
          from (borelTrivialActionPolynomialEquiv_spec _ (fun _ _ => rfl)).2]
      exact borelCohomologyRingPullback_lambda _ hrsec
    simp only [eFact, Finset.mul_sum, map_sum, map_mul, map_pow, hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_pow, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      ← Polynomial.smul_C, map_zsmul, map_zsmul, map_zsmul, ← mul_assoc, mul_smul_comm]
  have hfactor : ∀ (j : Wt), characterWeightEulerFactor Fc
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T H ddesc hdesc).left (B j))
        ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ) =
      ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
        equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i) *
          (equivariantChowCoefficientMap Fc
            (equivariantChowCharacterGenerator ((j : ℤ) • χ))) ^
            ((V j).rank (genericPoint F.scheme) - i) := fun j => rfl
  intro j z qq
  have hLHS : localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
        (localizedEquivariantChowCap Fc (characterWeightEulerFactor Fc
          (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T H ddesc hdesc).left (B j))
          ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ)) z) =
      ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
        (coeff (algebraMap (EquivariantChowCoefficients.{0} 1)
            (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator ((j : ℤ) • χ)))) ^
            ((V j).rank (genericPoint F.scheme) - i) •
          localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
            (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
              (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
                (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) z) := by
    rw [hfactor j, localizedEquivariantChowCap_finset_sum]
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Stack.localizedEquivariantChowCap_mul, mul_apply_eq_comp, hcapwpow j,
      map_smul, Stack.localizedTrivialActionBettiCycleClass_smul, map_pow]
  have hcoeffsum : ∀ (s : Finset ℕ) (f : ℕ → Laur) (kk : ℤ),
      (∑ i ∈ s, f i).coeff kk = ∑ i ∈ s, (f i).coeff kk := by
    intro s f kk
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hpow : ∀ n : ℕ,
      (coeff (algebraMap (EquivariantChowCoefficients.{0} 1)
        (Localization (equivariantChowDenominators.{0} 1))
        (equivariantChowCharacterGenerator ((j : ℤ) • χ)))) ^ n =
        LaurentPolynomial.C (((j : ℤ) : ℂ) ^ n) * LaurentPolynomial.T (n : ℤ) := by
    intro n
    rw [hcoeffgen j, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    simp
  have hRHS : (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff z)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (qq * eFact j))))).coeff l =
      ∑ i ∈ Finset.range ((V j).rank (genericPoint F.scheme) + 1),
        (((j : ℤ) : ℂ) ^ ((V j).rank (genericPoint F.scheme) - i)) *
          (bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff z)
            ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) rsec hrsec
                (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
                  (qq * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
                    ((algebraicBundleSingularChernCharacter F.over
                        ((V j).rank (genericPoint F.scheme))
                      ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                      OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))).coeff
            (l - (((V j).rank (genericPoint F.scheme) - i : ℕ)) : ℤ) := by
    rw [hpol j qq, bigJFixed_componentScalar_sum_polynomial_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, bigJFixed_componentScalar_smul_coeff,
      bigJFixed_componentScalar_mul_X_pow_coeff, smul_eq_mul]
  rw [hLHS, hRHS]
  obtain ⟨P, hP⟩ := bigJFixed_component_linear A
    ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) rsec hrsec
        (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf qq)))
  rw [← hP, map_sum P, hcoeffsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, smul_eq_mul, hpow, mul_assoc, LaurentPolynomial.coeff_C_mul,
    mul_comm (LaurentPolynomial.T _) _, LaurentPolynomial.coeff_mul_T, hP]
  congr 1
  exact hchern j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z qq (l - (((V j).rank (genericPoint F.scheme) - i : ℕ)) : ℤ)

end HodgeAtoms

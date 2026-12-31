module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators Classical

namespace HodgeAtoms
open HodgeAtoms.Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Rpol" => EquivariantChowCoefficients.{0} 1
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Laur" => LaurentPolynomial ℂ

/-- A pure homology class selects its own cohomological degree in each
coefficient, with no change in the exponent of the parameter. -/
theorem bigJFixed_ordinary_scalar (M : TopCat.{0}) (v : ℕ) (z : Homology ℚ M v)
    (p : Polynomial (OrdinaryCohomologyRing M ℂ)) :
    bigJFixed_componentScalar M
      (DirectSum.of (fun j => Laur ⊗[ℚ] (Homology ℚ M j : Type)) v ((1 : Laur) ⊗ₜ[ℚ] z)) p =
    ∑ l ∈ p.support, LaurentPolynomial.T (l : ℤ) *
      algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v ((p.coeff l) v) z) := by
  let w := DirectSum.of (fun j => Laur ⊗[ℚ] (Homology ℚ M j : Type)) v ((1 : Laur) ⊗ₜ[ℚ] z)
  unfold bigJFixed_componentScalar
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [DirectSum.of_eq_same]
    dsimp only
    rw [TensorProduct.lift.tmul]
    exact congrArg (fun b : Laur => LaurentPolynomial.T (l : ℤ) * b)
      (one_mul (algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v ((p.coeff l) v) z)))
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    dsimp only
    rw [DirectSum.of_eq_of_ne _ _ _ hj, map_zero, mul_zero]
  · intro hv
    have he : w v = 0 := by
      by_contra hn
      exact hv (DFinsupp.mem_support_iff.mpr hn)
    unfold w at he
    apply Finset.sum_eq_zero
    intro l _
    dsimp only
    rw [he, map_zero, mul_zero]

/-- The same coefficients used to clear a localized fixed cycle into ordinary
lifts compute its scalar by ordinary mixed Kronecker pairings. -/
theorem bigJFixed_lift_pairing (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (proper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Lloc →+* Laur) :
    let X := trivialEquivariantDMStack G hG 1
    let A := complexAlgebraicSpaceRealization.obj M
    let z : LocalizedTrivialActionBettiIndex 1 G → equivariantChowTotalModule X := fun i =>
      DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2)
    ∀ (x : LocalizedEquivariantChow X) (a : Lloc)
      (s : Finset (LocalizedTrivialActionBettiIndex 1 G))
      (c : LocalizedTrivialActionBettiIndex 1 G → Rpol),
      a • x = LocalizedEquivariantChow.tmul X 1
        (∑ i ∈ s, equivariantOpCap X (equivariantChowCoefficientMap X (c i)) (z i)) →
      ∀ p : Polynomial (OrdinaryCohomologyRing A ℂ),
      coeff a * bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff x) p =
        ∑ i ∈ s, coeff (algebraMap Rpol Lloc (c i)) *
          ∑ l ∈ p.support, LaurentPolynomial.T (l : ℤ) *
            algebraMap ℂ Laur (mixedKroneckerPairing ℂ A (2 * i.2.1) ((p.coeff l) (2 * i.2.1))
              (properDMStackBettiCycleClass hG proper π hc i.2.1 i.2.2)) := by
  intro X A z x a s c h p
  obtain ⟨P,hP⟩ := bigJFixed_component_linear A p
  let t : (equivariantChowTotalModule X : Type _) →+ LocalizedEquivariantChow X :=
    ⟨⟨LocalizedEquivariantChow.tmul X 1, LocalizedEquivariantChow.tmul_zero X 1⟩,
      LocalizedEquivariantChow.tmul_add X 1⟩
  change a • x = t _ at h
  rw [← hP, ← smul_eq_mul, ← map_smul, ← localizedTrivialActionBettiCycleClass_smul,
    h, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : t (equivariantOpCap X (equivariantChowCoefficientMap X (c i)) (z i)) =
      algebraMap Rpol Lloc (c i) • localizedHomogeneousChowClass X (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2) := by
    refine Eq.trans ?_ (congrArg (fun b : LocalizedEquivariantChow X =>
      algebraMap Rpol Lloc (c i) • b) (localizedHomogeneousChowClass_eq X (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2)).symm)
    exact ((LocalizedEquivariantChow.smul_tmul X (algebraMap Rpol Lloc (c i)) 1 (z i)).trans
      (LocalizedEquivariantChow.tmul_algebraMap X (c i) 1 (z i))).symm
  rw [ht, localizedTrivialActionBettiCycleClass_smul, map_smul, smul_eq_mul,
    localizedTrivialActionBettiCycleClass_lift, hP, bigJFixed_ordinary_scalar]

end HodgeAtoms

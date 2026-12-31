module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.cone_restriction_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_spec_level_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

/-- A completed element whose level zero components are represented by cone tensors without constant
term has zero restriction to `Q = b = 0`, computed in any completion package, over any family of
curve cones, that is equal to the given one. -/
theorem coneBulkZeroRestriction_eqToIso_eq_zero_of_family
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {Idx : Type} {M : Idx → Type} {inst : ∀ i, AddCommMonoid (M i)} {d : {a : ℕ // 0 < a} → ℕ}
    (tc : Σ (QW : Idx) (degQ : M QW →+ ℤ) (eQ : M QW →+ ℝ),
      ConeBulkCompletionData R S GS (M QW) degQ eQ d)
    {C : Idx} {degM : M C →+ ℤ} {wt : M C →+ ℝ}
    (D : ConeBulkCompletionData R S GS (M C) degM wt d)
    (htc : tc = ⟨C, degM, wt, D⟩)
    {T : AlgCat R} (heq : T = coneBulkCompletedAlgebra tc.2.2.2) (hT : D.algebra = T) (y : T)
    (h : ∀ w : ℤ, ∃ z, coneBulkConstantTerm R S (M C) d z = 0 ∧
      (D.quotData.quotientTower w).limπ 0
          (degreewiseCompletionComponent D.quotData
            ((eqToIso (hT.symm.trans D.algebra_eq)).toAlgEquiv y) w) =
        (D.quotData.quotientTower w).limπ 0 (degreewiseCompletionComponent D.quotData
          (degreewiseCompletionCanonicalMap D.quotData z) w)) :
    coneBulkZeroRestriction tc.2.2.2 ((eqToIso heq).toAlgEquiv y) = 0 := by
  subst htc
  subst hT
  refine coneBulkZeroRestriction_eq_zero_of_level_zero_rep D _ fun w => ?_
  exact h w

/-- For any target completion satisfying the center substitution predicate, the restriction to
`Q = b = 0` of the image of the Novikov monomial of a curve class with nonzero image vanishes. The
restriction is taken in any completion package `tc` equal to that target. -/
theorem centerLaurentSeriesSubstitutionSpec_zeroRestriction_family
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    {Idx : Type} {M : Idx → Type} {inst : ∀ i, AddCommMonoid (M i)} {C : Idx}
    {degC : M C →+ ℤ} {wt : M C →+ ℝ} {degA : ℤ}
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tc : Σ (QW : Idx) (degQ : M QW →+ ℤ) (eQ : M QW →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        (M QW) (inst QW) degQ eQ d)
    {tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 (M C) (inst C) degC wt d}
    (htc : tc = ⟨C, degC, wt, tgt⟩)
    {π : effectiveNumericalCurveClasses Z.over.hom →+ M C}
    {ν : effectiveNumericalCurveClasses Z.over.hom →+ ℤ}
    {T : AlgCat ℂ} {F : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* T}
    (h : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd (M C) degC wt degA
      laur tgt π ν T F)
    (c : effectiveNumericalCurveClasses Z.over.hom) (hc : π c ≠ 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ heq : T = coneBulkCompletedAlgebra tc.2.2.2,
      coneBulkZeroRestriction tc.2.2.2 ((eqToIso heq).toAlgEquiv
        (F (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c))) = 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro heq
  obtain ⟨hT, h1⟩ := centerLaurentSeriesSubstitutionSpec_level_zero Z AZ hAZ L φ e hφ hunit d j hj
    hd (M C) degC wt degA laur tgt π ν T F h c hc
  exact coneBulkZeroRestriction_eqToIso_eq_zero_of_family (inst := inst) tc tgt htc heq hT _ h1

end HodgeAtoms

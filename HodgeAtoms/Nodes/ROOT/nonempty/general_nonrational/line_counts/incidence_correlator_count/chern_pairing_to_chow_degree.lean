module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import Mathlib.CategoryTheory.Sites.Adjunction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.RingTheory.GradedAlgebra.FiniteType

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory AlgebraicTopology
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

open ChernPairing

/-- For `a + b = 4`, the mixed Kronecker pairing of `H₁^(5-a) ∪ H₂^(5-b)` with the rational
projective cycle class of `1 ⊗ α` on `ℙ⁵_ℂ × ℙ⁵_ℂ` equals the proper degree of the zero-cycle
class `c₁(pr₁^* 𝒪(1))^(5-a) ∩ c₁(pr₂^* 𝒪(1))^(5-b) ∩ α`, cast from `ℤ` to `ℂ`. -/
@[blueprint "incidence_correlator_count_chern_pairing_to_chow_degree"]
theorem incidence_correlator_count_chern_pairing_to_chow_degree
    (a b : ℕ) (hab : a + b = 4) :
    let P5O : Over (Spec (CommRingCat.of ℂ)) := (standardProjectiveO1 5).1
    let O1 : InvertibleSheaf P5O.left := (standardProjectiveO1 5).2
    let W55 : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (pullback.fst P5O.hom P5O.hom ≫ P5O.hom)
    let pr1 : W55 ⟶ P5O := Over.homMk (pullback.fst P5O.hom P5O.hom) rfl
    let pr2 : W55 ⟶ P5O := Over.homMk (pullback.snd P5O.hom P5O.hom) pullback.condition.symm
    let L1 : InvertibleSheaf W55.left := (InvertibleSheaf.pullback pr1.left).obj O1
    let L2 : InvertibleSheaf W55.left := (InvertibleSheaf.pullback pr2.left).obj O1
    letI : W55.left.Over (Spec (CommRingCat.of ℂ)) := ⟨W55.hom⟩
    letI : IsProper (W55.left ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
    letI : IsLocallyNoetherian W55.left :=
      LocallyOfFiniteType.isLocallyNoetherian (W55.left ↘ Spec (CommRingCat.of ℂ))
    ∀ [Smooth P5O.hom] [IsProjective W55.hom] [AlgebraicGeometry.IsIntegral W55.left],
    let TP : TopCat := TopCat.of (ComplexPoint P5O)
    let TW : TopCat := TopCat.of (ComplexPoint W55)
    let changeC (T : TopCat.{0}) (n : ℕ) :
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
          T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun x =>
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ T).1).hom).hom x
    let hP5 : TP.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      changeC TP 2 (hyperplaneClass P5O (𝟙 P5O))
    let H1 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr1)) 2).hom hP5
    let H2 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr2)) 2).hom hP5
    let H1pow := (singularCohomologyCupPower TW H1).1 (5 - a)
    let H2pow := (singularCohomologyCupPower TW H2).1 (5 - b)
    let cup12 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12 :=
      TW.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 (by omega) H1pow H2pow
    ∀ α : ChowGroup W55.left 6,
      haveI := L1.property
      haveI := L2.property
      let z0 : ChowGroup W55.left 0 :=
        ChernOperators.chernCapPow ℂ L1.obj (5 - a) 0
          (Eq.mp (congrArg (ChowGroup W55.left) (by omega : (5 - a : ℤ) = 0 + ((5 - a : ℕ) : ℤ)))
            (ChernOperators.chernCapPow ℂ L2.obj (5 - b) (5 - a : ℤ)
              (Eq.mp (congrArg (ChowGroup W55.left) (by omega : (6 : ℤ) = (5 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
                α)))
      mixedKroneckerPairing ℂ TW 12 cup12 (projectiveCycleClass W55 6 ((1 : ℚ) ⊗ₜ[ℤ] α)) =
        (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W55.left).1 z0 : ℤ) : ℂ) := by
  intro P5O O1 W55 pr1 pr2 L1 L2 _ _ _ TP TW changeC hP5 H1 H2 H1pow H2pow cup12 α z0
  -- Establish geometric instances on `P5O` and `W55`.
  let : W55.left.Over (Spec (CommRingCat.of ℂ)) := ⟨W55.hom⟩
  have : IsProper (W55.left ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
  have : LocallyOfFiniteType (W55.left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  have : SmoothOfRelativeDimension 5 P5O.hom := p5_and_w55_props.1
  have : Smooth P5O.hom := p5_and_w55_props.2.1
  have : IsProjective P5O.hom := p5_and_w55_props.2.2.1
  have : AlgebraicGeometry.IsIntegral P5O.left := p5_and_w55_props.2.2.2.1
  have : SmoothOfRelativeDimension 10 W55.hom := p5_and_w55_props.2.2.2.2.1
  have : Smooth W55.hom := p5_and_w55_props.2.2.2.2.2.1
  have : IsProjective W55.hom := p5_and_w55_props.2.2.2.2.2.2.1
  have : AlgebraicGeometry.IsIntegral W55.left := p5_and_w55_props.2.2.2.2.2.2.2.1
  have : IsLocallyNoetherian W55.left := p5_and_w55_props.2.2.2.2.2.2.2.2.1
  have : LocallyOfFiniteType W55.hom := p5_and_w55_props.2.2.2.2.2.2.2.2.2.1
  have : IsSeparated W55.hom := p5_and_w55_props.2.2.2.2.2.2.2.2.2.2.1
  have : QuasiCompact W55.hom := p5_and_w55_props.2.2.2.2.2.2.2.2.2.2.2
  have : LocallyOfFiniteType P5O.hom := inferInstance
  have : QuasiCompact P5O.hom := inferInstance
  have : T2Space (ComplexPoint P5O) := inferInstance
  have : SecondCountableTopology (ComplexPoint P5O) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5O)
  have : T2Space (ComplexPoint W55) := inferInstance
  have : SecondCountableTopology (ComplexPoint W55) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 10 → ℂ) (ComplexPoint W55)
  have hSepP5 : P5O.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from P5O.hom]; infer_instance
  have hSepW : W55.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from W55.hom]; infer_instance
  -- Step 1: `changeC` commutes with `mixedKroneckerPairing` vs `singularKronecker ℚ`.
  have hMixedChange : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
      (z : AlgebraicTopology.Singular.Homology ℚ T n),
      mixedKroneckerPairing ℂ T n (changeC T n x) z =
        algebraMap ℚ ℂ ((T.singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ n x).hom z) :=
    changeQC_mixedKronecker
  -- Step 2: Express `H1, H2` as `changeC TW 2 c1Q(L1)` and `changeC TW 2 c1Q(L2)`.
  let c1Q (N : InvertibleSheaf W55.left) :
      TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass W55 hSepW N
  have hH_eq : ∀ (pr : W55 ⟶ P5O),
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr)) 2).hom hP5 =
        changeC TW 2 (c1Q ((InvertibleSheaf.pullback pr.left).obj O1)) := by
    intro pr
    let g : TW ⟶ TP := TopCat.ofHom (Point.continuousMap pr)
    -- Naturality of `changeC` along `g`: `g^* (changeC TP 2 x) = changeC TW 2 (g^* x)`.
    have hNatChange : ∀ x : TP.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
        (TopCat.singularCohomologyMap g 2).hom (changeC TP 2 x) =
          changeC TW 2 ((TopCat.singularCohomologyMap g 2).hom x) :=
      changeQC_naturality_two g
    rw [hNatChange]
    congr 1
    -- Now show `g^* (hyperplaneClass P5O (𝟙 P5O)) = c1Q (pr^* O1)` using
    -- `rationalFirstChern_eq_of_constantDimension` + `algebraicLineBundleFirstChernClass_pullback`!
    have hP5_chern : hyperplaneClass P5O (𝟙 P5O) =
        (integralCoefficientMap TP 2).hom
          ((cochainModelComparison ℤ TP 2).hom
            (algebraicLineBundleFirstChernClass P5O 5
              ((InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1))) := by
      exact rationalFirstChern_eq_of_constantDimension P5O 5 hSepP5 _
    have hW_chern : c1Q ((InvertibleSheaf.pullback pr.left).obj O1) =
        (integralCoefficientMap TW 2).hom
          ((cochainModelComparison ℤ TW 2).hom
            (algebraicLineBundleFirstChernClass W55 10
              ((InvertibleSheaf.pullback pr.left).obj O1))) :=
      rationalFirstChern_eq_of_constantDimension W55 10 hSepW _
    rw [hP5_chern, hW_chern]
    have hnat := integralCoefficientMap_cochainModelComparison_natural 2 g
      (algebraicLineBundleFirstChernClass P5O 5
        ((InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1))
    refine hnat.symm.trans ?_
    congr 2
    rw [algebraicLineBundleFirstChernClass_pullback W55 P5O 10 5 pr
      ((InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1)]
    -- `pr^* ((𝟙)^* O1) ≅ pr^* O1`.
    have hIso : ((InvertibleSheaf.pullback pr.left).obj
        ((InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1)).obj ≅
        ((InvertibleSheaf.pullback pr.left).obj O1).obj :=
      (Scheme.Modules.pullback pr.left).mapIso ((Scheme.Modules.pullbackId P5O.left).app O1.obj)
    exact algebraicLineBundleFirstChernClass_of_iso W55 10 ⟨hIso⟩
  have hH1 : H1 = changeC TW 2 (c1Q L1) := hH_eq pr1
  have hH2 : H2 = changeC TW 2 (c1Q L2) := hH_eq pr2
  -- Step 3: `changeC` preserves cup products and unit class, so `cup12 = changeC TW 12 cup12Q`.
  have hChangeUnit : changeC TW 0 (TW.singularCohomologyZeroOne (k := ℚ)) =
      TW.singularCohomologyZeroOne (k := ℂ) := changeQC_zeroOne TW
  let H1Qpow := (singularCohomologyCupPower TW (c1Q L1)).1 (5 - a)
  let H2Qpow := (singularCohomologyCupPower TW (c1Q L2)).1 (5 - b)
  let cup12Q : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 12 :=
    TW.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
      (2 * (5 - a)) (2 * (5 - b)) 12 (by omega) H1Qpow H2Qpow
  have hChangeCup : ∀ (p q n : ℕ) (h : p + q = n)
      (u : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (v : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      changeC TW n (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom p q n h u v) =
        TW.singularCup ℂ (λ_ _).inv (λ_ _).hom p q n h (changeC TW p u) (changeC TW q v) := by
    rintro p q _ rfl u v
    exact singularCoefficientChange_cup TW (algebraMap ℚ ℂ) p q u v
  have hChangePow : ∀ (u : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (k : ℕ),
      changeC TW (2 * k) ((singularCohomologyCupPower TW u).1 k) =
        (singularCohomologyCupPower TW (changeC TW 2 u)).1 k := by
    intro u k
    induction k with
    | zero =>
      rw [(singularCohomologyCupPower TW u).2.1,
        (singularCohomologyCupPower TW (changeC TW 2 u)).2.1]
      dsimp only [Nat.mul_zero]
      erw [← TopCat.singularCohomologyZeroOne_def (k := ℚ) TW,
        ← TopCat.singularCohomologyZeroOne_def (k := ℂ) TW]
      exact hChangeUnit
    | succ k ih =>
      rw [(singularCohomologyCupPower TW u).2.2.1 k,
        (singularCohomologyCupPower TW (changeC TW 2 u)).2.2.1 k,
        hChangeCup (2 * k) 2 (2 * (k + 1)) (by ring), ih]
  have hCup12Eq : cup12 = changeC TW 12 cup12Q := by
    dsimp only [cup12, cup12Q, H1pow, H2pow, H1Qpow, H2Qpow]
    rw [hH1, hH2, ← hChangePow (c1Q L1) (5 - a), ← hChangePow (c1Q L2) (5 - b),
      ← hChangeCup]
  have hCapPow : ∀ (N : InvertibleSheaf W55.left) (d k : ℕ)
      (β : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k))
      (γ : ChowGroup W55.left ((k + d : ℕ) : ℤ)),
      have := N.property
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
        (2 * (k + d))
        (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * d) (2 * k) (2 * (k + d)) (by omega)
          ((singularCohomologyCupPower TW (c1Q N)).1 d) β)).hom
        (projectiveCycleClass W55 ((k + d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * k) β).hom
        (projectiveCycleClass W55 (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (ChernOperators.chernCapPow ℂ N.obj d (k : ℤ)
            (Eq.mp (congrArg (ChowGroup W55.left)
              (show ((k + d : ℕ) : ℤ) = (k : ℤ) + (d : ℤ) by omega)) γ)))) :=
    kronecker_cup_chernCapPow W55 10 hSepW
  -- Step 6: Chain `hCapPow` for `L2` (degree `5 - b`) and `L1` (degree `5 - a`) and finish with
  -- `zero_cycle_degree_trace`!
  rw [hCup12Eq, hMixedChange]
  -- Commute `H1Qpow` and `H2Qpow` (both even degree) via `TopCat.singularCup_gradedComm`
  -- so we cap `L2` first and `L1` second, matching `z0`!
  have hFinalQ :
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 12 cup12Q).hom
        (projectiveCycleClass W55 6 ((1 : ℚ) ⊗ₜ[ℤ] α)) =
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (TW.singularCohomologyZeroOne (k := ℚ))).hom
        (projectiveCycleClass W55 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) :=
    kronecker_two_chernCapPows W55 10 hSepW a b hab L1 L2 α
  rw [hFinalQ, ← hMixedChange TW 0, hChangeUnit, zero_cycle_degree_trace W55 ((1 : ℚ) ⊗ₜ[ℤ] z0)]
  -- `properDegreeOfZeroCycles.2 (1 ⊗ₜ z0) = ((properDegreeOfZeroCycles.1 z0 : ℤ) : ℚ)`.
  have hDeg : (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W55.left).2 ((1 : ℚ) ⊗ₜ[ℤ] z0) =
      ((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W55.left).1 z0 : ℚ) := by
    simp [HodgeAtoms.Chow.properDegreeOfZeroCycles]
  rw [hDeg]
  simp

end HodgeAtoms

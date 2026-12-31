module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.euler_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.coefficient_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.cup_power
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Sets.Opens
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct Classical

namespace HodgeAtoms

/-- For a smooth proper projective complex scheme `X`, carrying a rational singular
cohomology class to ULift rational coefficients by the actual comparison, then applying
`complexCoefficients`, then carrying it back by the actual comparison, is the ordinary
rational-to-complex coefficient change `rationalToComplexCohomology`. -/
theorem complexCoefficients_actualIso_eq_rationalToComplex
    (X : Over (Spec ↧ℂ)) [IsProper X.hom]
    [IsProjective X.hom] [Smooth X.hom]
    (n : ℕ)
    (x : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :
    ((actualComplexPointSingularCohomologyULiftIso X ℂ n).hom
      ((complexCoefficients (ComplexPoint X) n).1.1
        (((actualComplexPointSingularCohomologyULiftIso X ℚ n).inv).hom x))) =
      rationalToComplexCohomology (TopCat.of (ComplexPoint X)) n x := by
  have hcc : (complexCoefficients (ComplexPoint X) n).1.1 =
      (((singularCoefficientChange (algebraMap ℚ ℂ)
        (TopCat.of (ComplexPoint X))).1.2 n).hom) := by
    have h1 := (complexCoefficients (ComplexPoint X) n).2.1
    have h2 := (rationalToComplexBettiCoefficients
      (TopCat.of (ComplexPoint X))).2.2.1 n
    exact (congrArg Prod.fst h1).trans (congrArg (fun f => ModuleCat.Hom.hom f) h2)
  rw [hcc, rationalToComplexCohomology_apply,
    actualComplexPointSingularCohomologyULiftIso_eq_mapIso X ℂ n,
    actualComplexPointSingularCohomologyULiftIso_eq_mapIso X ℚ n]
  simp only [ModuleCat.comp_apply, Functor.mapIso_inv, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, ModuleCat.restrictScalars.map_apply]
  rfl

/-- The mixed Kronecker pairing of the cup product of two classes obtained by the
rational-to-complex coefficient change, evaluated on a rational homology class, is the
image in `ℂ` of the rational mixed Kronecker pairing of the rational cup product with
that homology class. -/
theorem mixedKronecker_rationalToComplex_cup (T : TopCat.{0}) (p q : ℕ)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)
    (z : AlgebraicTopology.Singular.Homology ℚ T (p + q)) :
    mixedKroneckerPairing ℂ T (p + q)
        (T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q (p + q) rfl
          (rationalToComplexCohomology T p a) (rationalToComplexCohomology T q b)) z =
      algebraMap ℚ ℂ (mixedKroneckerPairing ℚ T (p + q)
        (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) z) := by
  have hcup0 := (rationalToComplex_pullback_cup_unit (𝟙 T)).2.1 p q a b
  have hr : ∀ (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology T n x =
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
              (ComplexShape.up ℕ) n).mapIso (singularCochainULiftIso ℂ T).1).hom).hom x :=
    fun n x => rationalToComplexCohomology_apply T n x
  have hcup : rationalToComplexCohomology T (p + q)
        (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) =
      T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q (p + q) rfl
        (rationalToComplexCohomology T p a) (rationalToComplexCohomology T q b) := by
    simp only [hr]
    exact hcup0
  rw [← hcup, ChernPairing.changeQC_mixedKronecker, mixedKroneckerPairing_rat_apply]

/-- The second cup power of a rational class of degree two is its cup square. -/
private theorem cupPower_two (T : TopCat.{0})
    (P : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    (singularCohomologyCupPower T P).1 2 =
      T.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P := by
  have h1 : (singularCohomologyCupPower T P).1 1 = P := by
    rw [(singularCohomologyCupPower T P).2.2.1 0, (singularCohomologyCupPower T P).2.1]
    erw [← TopCat.singularCohomologyZeroOne_def (k := ℚ) T]
    exact T.singularCup_singularCohomologyZeroOne_left (by omega) P
  rw [(singularCohomologyCupPower T P).2.2.1 1, h1]

/-- The rational first Chern class of the dual of an invertible sheaf on a smooth projective
complex scheme of constant dimension is the negative of that of the sheaf. -/
private theorem rationalFirstChern_dual (W : Over (Spec (CommRingCat.of ℂ))) (m : ℕ)
    [Smooth W.hom] [SmoothOfRelativeDimension m W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    (hSep : W.left.IsSeparated) (N : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left) :
    (show (TopCat.of (ComplexPoint W)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
      rationalAlgebraicLineBundleFirstChernClass W hSep N.dual) =
      -(show (TopCat.of (ComplexPoint W)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
      rationalAlgebraicLineBundleFirstChernClass W hSep N) := by
  rw [rationalFirstChern_eq_of_constantDimension W m hSep N.dual,
    rationalFirstChern_eq_of_constantDimension W m hSep N,
    algebraicLineBundleFirstChernClass_dual W m N, map_neg, map_neg]
  rfl

/-- On a smooth projective integral complex surface, the pairing of the cup square of the rational
first Chern class of an invertible sheaf with the rational fundamental class is the degree of the
twofold cap product of the fundamental cycle with the first Chern class. -/
private theorem kronecker_chernSquare_fundamental (W : Over (Spec (CommRingCat.of ℂ)))
    [IsProper (W.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth W.hom] [SmoothOfRelativeDimension 2 W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (hSep : W.left.IsSeparated) (N : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left)
    (hξ : genericPoint W.left ∈ pointsOfDimension W.left ((2 : ℕ) : ℤ)) :
    haveI := N.property
    ((TopCat.of (ComplexPoint W)).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ 4
      ((singularCohomologyCupPower (TopCat.of (ComplexPoint W))
        (rationalAlgebraicLineBundleFirstChernClass W hSep N)).1 2)).hom
        (rationalFundamentalClass 2 W) =
      (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W.left).1
        (ChernOperators.chernCapPow ℂ N.obj 2 0
          (Eq.mp (congrArg (ChowGroup W.left) (zero_add ((2 : ℕ) : ℤ)).symm)
            (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint W.left) (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩))) : ℤ) : ℚ) := by
  have := N.property
  let T : TopCat := TopCat.of (ComplexPoint W)
  let c : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass W hSep N
  let γ : ChowGroup W.left ((2 : ℕ) : ℤ) :=
    cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint W.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩
  let z0 : ChowGroup W.left 0 := ChernOperators.chernCapPow ℂ N.obj 2 0
    (Eq.mp (congrArg (ChowGroup W.left) (zero_add ((2 : ℕ) : ℤ)).symm) γ)
  have hK := ChernPairing.kronecker_cup_chernCapPow W 2 hSep N 2 0
    (T.singularCohomologyZeroOne (k := ℚ)) γ
  have hone : T.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * 2) (2 * 0) (2 * (0 + 2)) (by omega)
      ((singularCohomologyCupPower T c).1 2) (T.singularCohomologyZeroOne (k := ℚ)) =
      (singularCohomologyCupPower T c).1 2 :=
    T.singularCup_singularCohomologyZeroOne_right (by omega) _
  have hfund : projectiveCycleClass W ((2 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ) =
      rationalFundamentalClass 2 W :=
    (integralCycleClass_apply W 2 γ).symm.trans (integralCycleClass_genericPoint W 2 hξ)
  have hdeg : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
      (T.singularCohomologyZeroOne (k := ℚ))).hom
      (projectiveCycleClass W 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) =
      (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W.left).1 z0 : ℤ) : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← ChernPairing.changeQC_mixedKronecker T 0, ChernPairing.changeQC_zeroOne,
      zero_cycle_degree_trace W ((1 : ℚ) ⊗ₜ[ℤ] z0)]
    congr 1
    simp [HodgeAtoms.Chow.properDegreeOfZeroCycles]
  refine Eq.trans ?_ (hK.trans hdeg)
  refine congrArg₂ (fun u v => (T.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) ℚ 4 u).hom v) hone.symm hfund.symm

/-- The self-intersection number of an invertible sheaf on a smooth projective complex
surface equals the mixed Kronecker pairing of the cup square of the complexified rational
first Chern class with the rational fundamental class. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.cup_degree.intersection_cup_pairing"]
theorem cupDegreeIntersectionCupPairing
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)
    (η : (TopCat.of (ComplexPoint S.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (hη : η = rationalAlgebraicLineBundleFirstChernClass S.over
      (by
        rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from S.over.hom]
        infer_instance) L) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    have hN : AlgebraicGeometry.IsNoetherian S.scheme := inferInstance
    letI : IsLocallyNoetherian S.over.left :=
      AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
    have hft : LocallyOfFiniteType S.structureMap := inferInstance
    letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
    letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
    letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
    ((TauCeti.AlgebraicGeometry.Chow.intersectionNumber ℂ S.scheme L L : ℤ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
        ((TopCat.of (ComplexPoint S.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom
            ((complexCoefficients S.analyticPoint 2).1.1
              (((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η)))
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom
            ((complexCoefficients S.analyticPoint 2).1.1
              (((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η))))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint S.over)) 4
          (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 2 S.over)))) := by
  intro hN hft
  have : SmoothOfRelativeDimension 2 S.over.hom := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap :=
      inferInstance
    rwa [hd] at h
  have : IsLocallyNoetherian S.over.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
  have : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
  subst hη
  have hSep : S.over.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from S.over.hom]
    infer_instance
  have : IsProper (S.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProper S.structureMap)
  have : T2Space (ComplexPoint S.over) := inferInstance
  have : SecondCountableTopology (ComplexPoint S.over) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ) (ComplexPoint S.over)
  let T : TopCat := TopCat.of (ComplexPoint S.over)
  let N : TauCeti.AlgebraicGeometry.InvertibleSheaf S.over.left := L.dual
  have := N.property
  have hInv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible S.over.left.presheaf
      S.over.left.ringCatSheaf.property N.obj :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible N.obj N.property
  have hKrull : topologicalKrullDim S.over.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := S.over.hom) (d := 2)
  have hξ : genericPoint S.over.left ∈ pointsOfDimension S.over.left ((2 : ℕ) : ℤ) :=
    genericPoint_mem_pointsOfDimension_of_smooth S.over 2
  let c : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass S.over hSep L
  let z0 : ChowGroup S.over.left 0 := ChernOperators.chernCapPow ℂ N.obj 2 0
    (Eq.mp (congrArg (ChowGroup S.over.left) (zero_add ((2 : ℕ) : ℤ)).symm)
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint S.over.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩))
  have hA : TauCeti.AlgebraicGeometry.Chow.intersectionNumber ℂ S.over.left L L =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ S.over.left).1 z0 := by
    refine (intersectionNumber_self_eq_numerical_dual hKrull.le L).trans ?_
    refine (Stacks.AlgebraicGeometry.intersectionNumber_eq_capDegree_of_le ℂ 2
      (S.over.left ↘ Spec (CommRingCat.of ℂ)) (𝟙 S.over.left) hKrull.le (fun _ => N.obj)).trans ?_
    refine (congrArg _ (tauCeti_chowEquiv_genericPoint (k := ℂ) ((2 : ℕ) : ℤ) hξ).symm).trans ?_
    exact capDegree_tauCeti_chowEquiv (k := ℂ) N.obj 2 _
  have hsq : T.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl c c =
      (singularCohomologyCupPower T (rationalAlgebraicLineBundleFirstChernClass S.over hSep N)).1
        2 := by
    rw [← cupPower_two T c]
    have hdual : (show T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
        rationalAlgebraicLineBundleFirstChernClass S.over hSep N) = -c :=
      rationalFirstChern_dual S.over 2 hSep L
    refine Eq.trans ?_ (congrArg (fun t => (singularCohomologyCupPower T t).1 2) hdual).symm
    refine Eq.trans ?_ (singularCohomologyCupPower_neg T c 2).symm
    simp
  have hB : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 4
      (T.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl c c)).hom
        (rationalFundamentalClass 2 S.over) =
      (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ S.over.left).1 z0 : ℤ) : ℚ) := by
    rw [hsq]
    exact kronecker_chernSquare_fundamental S.over hSep N hξ
  have hC : mixedKroneckerPairing ℂ T 4
      (T.singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        (rationalToComplexCohomology T 2 c) (rationalToComplexCohomology T 2 c))
        (rationalFundamentalClass 2 S.over) =
      ((TauCeti.AlgebraicGeometry.Chow.intersectionNumber ℂ S.over.left L L : ℤ) : ℂ) := by
    refine (mixedKronecker_rationalToComplex_cup T 2 2 c c _).trans ?_
    refine (congrArg (algebraMap ℚ ℂ) (mixedKroneckerPairing_rat_apply T 4 _ _)).trans ?_
    refine (congrArg (algebraMap ℚ ℂ) hB).trans ?_
    rw [hA]
    simp
  have hc := complexCoefficients_actualIso_eq_rationalToComplex S.over 2 c
  refine hC.symm.trans ?_
  refine congrArg₂ (fun u v => mixedKroneckerPairing ℂ T 4 u v)
    (congrArg (fun t => T.singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl t t) hc.symm) ?_
  exact rationalFundamentalClass_eq_coefficientChange 2 S.over

end HodgeAtoms

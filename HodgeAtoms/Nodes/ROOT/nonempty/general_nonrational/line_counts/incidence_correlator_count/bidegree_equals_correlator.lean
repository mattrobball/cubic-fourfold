module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_equals_correlator_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_general_position
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.degree_one_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- For a smooth cubic fourfold `X ⊂ P⁵_ℂ` cut out by `F` and natural numbers `a + b = 4`,
the fourfold bidegree top intersection number on `P^a × P^b` equals the numerical genus-zero
two-point primary Gromov–Witten correlator `⟨P^(5-a), P^(5-b)⟩_{0,2,ℓ}` in numerical degree one. -/
@[blueprint "incidence_correlator_count_bidegree_equals_correlator"]
theorem incidence_correlator_count_bidegree_equals_correlator
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let HQ : ℕ → Type _ := fun k ↦
      ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ T).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let γ : ℕ → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      fun c ↦ DirectSum.lof ℂ ℕ _ (2 * c) ((HodgeAtoms.singularCohomologyCupPower T P).1 c)
    letI : IsProjective («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    ∀ (e : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
        («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom ≃+ ℕ) (a b : ℕ) (hab : a + b = 4),
      ((bidegreeTopIntersection a b hab : ℤ) : ℂ) =
        HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1) ![γ (5 - a), γ (5 - b)] := by
  intro Y V T i HQ HC P γ e a b hab
  have : AlgebraicGeometry.Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : AlgebraicGeometry.IsProjective Y.hom :=
    cubicHypersurface_isProjective F hF hhom hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left :=
    (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : SmoothOfRelativeDimension 4 V.structureMap := by
    change SmoothOfRelativeDimension 4 Y.hom
    exact cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have hCountEq :
      ((bidegreeTopIntersection a b hab : ℤ) : ℂ) =
        HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1) ![γ (5 - a), γ (5 - b)] := by
    classical
    let changeC (T0 : TopCat.{0}) (n : ℕ) :
        T0.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
          T0.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun x =>
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ T0).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T0).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ T0).1).hom).hom x
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
      MvPolynomial.gradedAlgebra
    let P5O : Over (Spec (CommRingCat.of ℂ)) := (standardProjectiveO1 5).1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5O.left := (standardProjectiveO1 5).2
    let W55 : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (Limits.pullback.fst P5O.hom P5O.hom ≫ P5O.hom)
    let pr1 : W55 ⟶ P5O := Over.homMk (Limits.pullback.fst P5O.hom P5O.hom) rfl
    let pr2 : W55 ⟶ P5O := Over.homMk (Limits.pullback.snd P5O.hom P5O.hom) Limits.pullback.condition.symm
    let L1 : TauCeti.AlgebraicGeometry.InvertibleSheaf W55.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pr1.left).obj O1
    let L2 : TauCeti.AlgebraicGeometry.InvertibleSheaf W55.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pr2.left).obj O1
    let P5 : Scheme.{0} := LineIncidence.P5
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) := LineIncidence.P5.toBase
    let Prod : Scheme.{0} := LineIncidence.p5Pair
    let diagP5 : P5 ⟶ Prod := LineIncidence.p5Diagonal
    let UopenP5 : Prod.Opens := LineIncidence.p5OffDiagonal
    let Inc : Scheme.{0} := LineIncidence.p5Inc
    let openImmP5 : Inc ⟶ Prod := LineIncidence.p5OffDiagonal.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) := LineIncidence.p5Inc.toBase
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ :=
      fun k => LineIncidence.lineCoeff F (k : ℕ)
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5O.hom :=
      HodgeAtoms.LineIncidence.standardProjectiveComparison_hom_toBase
    let cmpW55 : W55.left ⟶ Prod :=
      Limits.pullback.map P5O.hom P5O.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    haveI : IsIso cmpW55 := by
      dsimp only [cmpW55]
      infer_instance
    -- Geometric instances on `P5O`, `W55`, `Prod`, `Inc`, `X2`.
    haveI : SmoothOfRelativeDimension 5 (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) :=
      projective_space_smooth_relative_dimension 5
    haveI : SmoothOfRelativeDimension 5 P5O.hom := by
      rw [← hcmp]
      simpa only [Nat.zero_add] using
        smoothOfRelativeDimension_comp (n := 0) (m := 5) cmp.hom toBaseP5
    haveI : Smooth P5O.hom := SmoothOfRelativeDimension.smooth 5 P5O.hom
    haveI : IsProjective P5O.hom :=
      ⟨⟨{ ambientDimension := 5
          immersion := cmp.hom
          immersion_toBase := hcmp }⟩⟩
    haveI : IsReduced P5O.left := isReduced_of_smooth P5O.hom
    haveI : IrreducibleSpace P5O.left := by
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
      have hX0 : (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℂ) ∈
          (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by decide : 0 < (1 : ℕ))
          (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6))
      let botPt : ProjectiveSpectrum 𝒜 :=
        { asHomogeneousIdeal := ⊥
          isPrime := Ideal.isPrime_bot
          not_irrelevant_le := fun h => MvPolynomial.X_ne_zero (0 : Fin 6) (Ideal.mem_bot.mp (h hX0)) }
      have hGenPt : IsGenericPoint botPt (Set.univ : Set (ProjectiveSpectrum 𝒜)) := by
        rw [isGenericPoint_iff_specializes]
        intro y
        simp only [Set.mem_univ, iff_true]
        rw [specializes_iff_mem_closure, ← ProjectiveSpectrum.le_iff_mem_closure,
          ← ProjectiveSpectrum.as_ideal_le_as_ideal]
        exact bot_le
      exact { isPreirreducible_univ := hGenPt.isIrreducible.isPreirreducible
              toNonempty := ⟨botPt⟩ }
    haveI : IsIntegral P5O.left := isIntegral_of_irreducibleSpace_of_isReduced P5O.left
    let P5V : SmoothProjectiveComplexVariety :=
      { scheme := P5O.left
        isIntegral := inferInstance
        structureMap := P5O.hom
        smooth := inferInstance
        projective := inferInstance }
    have hP5Pow := schemePower_projective_integral P5V 2
    let eP5Pow : (schemePower P5O 2).left ≅ W55.left :=
      { hom := Limits.pullback.lift
          (Limits.WidePullback.π (fun _ : Fin 2 => P5O.hom) 0)
          (Limits.WidePullback.π (fun _ : Fin 2 => P5O.hom) 1)
          ((Limits.WidePullback.π_arrow (fun _ : Fin 2 => P5O.hom) 0).trans
            (Limits.WidePullback.π_arrow (fun _ : Fin 2 => P5O.hom) 1).symm)
        inv := Limits.WidePullback.lift W55.hom
          (fun j : Fin 2 => Fin.cases (Limits.pullback.fst P5O.hom P5O.hom)
            (fun _ => Limits.pullback.snd P5O.hom P5O.hom) j)
          (fun j => by
            fin_cases j
            · exact rfl
            · exact Limits.pullback.condition.symm)
        hom_inv_id := by
          apply Limits.WidePullback.hom_ext
          · intro j; fin_cases j
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Limits.WidePullback.lift_π _ _ _ _ 0)).trans
                  ((Limits.pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Limits.WidePullback.lift_π _ _ _ _ 1)).trans
                  ((Limits.pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Limits.WidePullback.lift_base _ _ _ _)).trans
                (((Category.assoc _ (Limits.pullback.fst P5O.hom P5O.hom) P5O.hom).symm.trans
                  ((congrArg (· ≫ P5O.hom) (Limits.pullback.lift_fst _ _ _)).trans
                    (Limits.WidePullback.π_arrow _ 0))).trans (Category.id_comp _).symm))
        inv_hom_id := by
          apply Limits.pullback.hom_ext
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
                ((Limits.WidePullback.lift_π _ _ _ _ 0).trans (Category.id_comp _).symm))
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
                ((Limits.WidePullback.lift_π _ _ _ _ 1).trans (Category.id_comp _).symm)) }
    have heP5Pow_w : eP5Pow.hom ≫ W55.hom = (schemePower P5O 2).hom := by
      dsimp only [eP5Pow, W55]
      exact (Category.assoc _ (Limits.pullback.fst P5O.hom P5O.hom) P5O.hom).symm.trans
        ((congrArg (· ≫ P5O.hom) (Limits.pullback.lift_fst _ _ _)).trans
          (Limits.WidePullback.π_arrow _ 0))
    haveI : IsIntegral W55.left := by
      haveI : IsIntegral (schemePower P5O 2).left := hP5Pow.1
      have hRed : IsReduced W55.left :=
        instIsClosedUnderIsomorphismsSchemeIsReduced.of_iso eP5Pow inferInstance
      have hIrr : IrreducibleSpace W55.left :=
        (Scheme.homeoOfIso eP5Pow).surjective.irreducibleSpace
          (Scheme.homeoOfIso eP5Pow).continuous
      exact isIntegral_of_irreducibleSpace_of_isReduced W55.left
    have : IsProjective W55.hom := by
      obtain ⟨⟨P⟩⟩ := hP5Pow.2.2.1
      have : IsClosedImmersion P.immersion := P.isClosedImmersion
      have : IsIso eP5Pow.inv :=
        ⟨eP5Pow.hom, eP5Pow.inv_hom_id, eP5Pow.hom_inv_id⟩
      exact ⟨⟨{ ambientDimension := P.ambientDimension
                immersion := eP5Pow.inv ≫ P.immersion
                immersion_toBase := by
                  rw [Category.assoc, P.immersion_toBase]
                  change eP5Pow.inv ≫ (schemePower P5O 2).hom = W55.hom
                  rw [← heP5Pow_w, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }⟩⟩
    letI : W55.left.Over (Spec (CommRingCat.of ℂ)) := ⟨W55.hom⟩
    haveI : IsProper (W55.left ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
    haveI : LocallyOfFiniteType (W55.left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
    haveI : IsLocallyNoetherian W55.left :=
      LocallyOfFiniteType.isLocallyNoetherian (W55.left ↘ Spec (CommRingCat.of ℂ))
    letI : Prod.Over (Spec (CommRingCat.of ℂ)) :=
      ⟨Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
    letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
    letI : openImmP5.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
    haveI : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType (Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5); infer_instance
    haveI : IsLocallyNoetherian Prod :=
      LocallyOfFiniteType.isLocallyNoetherian (Prod ↘ Spec (CommRingCat.of ℂ))
    haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType (openImmP5 ≫ (Prod ↘ Spec (CommRingCat.of ℂ))); infer_instance
    haveI : IsLocallyNoetherian Inc :=
      LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
    have hcmpW55_over : cmpW55 ≫ (Prod ↘ Spec (CommRingCat.of ℂ)) = W55.left ↘ Spec (CommRingCat.of ℂ) := by
      change cmpW55 ≫ Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
        Limits.pullback.fst P5O.hom P5O.hom ≫ P5O.hom
      rw [← Category.assoc, Limits.pullback.lift_fst, Category.assoc, hcmp]
    haveI : cmpW55.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcmpW55_over⟩
    haveI : (inv cmpW55).IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
      calc inv cmpW55 ≫ (W55.left ↘ Spec (CommRingCat.of ℂ))
          = inv cmpW55 ≫ (cmpW55 ≫ (Prod ↘ Spec (CommRingCat.of ℂ))) := by rw [hcmpW55_over]
        _ = (inv cmpW55 ≫ cmpW55) ≫ (Prod ↘ Spec (CommRingCat.of ℂ)) := by rw [Category.assoc]
        _ = Prod ↘ Spec (CommRingCat.of ℂ) := by rw [IsIso.inv_hom_id, Category.id_comp]⟩
    -- Morphisms `iP5`, `i2 : X2.left ⟶ Prod`, and `i2W55 : X2 ⟶ W55`.
    let X2 : Over (Spec (CommRingCat.of ℂ)) := schemePower V.over 2
    have hX2Props := schemePower_projective_integral V 2
    haveI : IsIntegral X2.left := hX2Props.1
    haveI : IsLocallyNoetherian X2.left := hX2Props.2.1
    haveI : IsProjective X2.hom := hX2Props.2.2.1
    haveI : LocallyOfFiniteType X2.hom := hX2Props.2.2.2.1
    haveI : IsSeparated X2.hom := hX2Props.2.2.2.2.1
    haveI : QuasiCompact X2.hom := hX2Props.2.2.2.2.2
    letI : X2.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X2.hom⟩
    haveI : LocallyOfFiniteType (X2.left ↘ Spec (CommRingCat.of ℂ)) := hX2Props.2.2.2.1
    let iP5 : V.over.left ⟶ P5 := i.left ≫ cmp.hom
    have hiP5 : iP5 ≫ toBaseP5 = V.over.hom :=
      (Category.assoc i.left cmp.hom toBaseP5).trans
        ((congrArg (i.left ≫ ·) hcmp).trans (Over.w i))
    let i2 : X2.left ⟶ Prod :=
      Limits.pullback.lift
        (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ iP5)
        (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ iP5)
        ((Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 toBaseP5).trans
          ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
            ((Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0).trans
              ((Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1).symm.trans
                ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ ·) hiP5.symm).trans
                  (Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1) iP5
                    toBaseP5).symm)))))
    have hi2 : i2 ≫ Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 = X2.hom :=
      (Category.assoc i2 (Limits.pullback.fst toBaseP5 toBaseP5) toBaseP5).symm.trans
        ((congrArg (· ≫ toBaseP5) (Limits.pullback.lift_fst _ _ _)).trans
          ((Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 toBaseP5).trans
            ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
              (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0))))
    letI : i2.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hi2⟩
    haveI : IsProper i2 := by
      haveI : IsProper X2.hom := inferInstance
      haveI : IsSeparated (Prod ↘ Spec (CommRingCat.of ℂ)) := by
        change IsSeparated (Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5); infer_instance
      exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) i2
        (Prod ↘ Spec (CommRingCat.of ℂ)) inferInstance (by
          change IsProper (i2 ≫ Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
          rw [hi2]; exact inferInstance)
    let i2W55 : X2 ⟶ W55 :=
      Over.homMk
        (Limits.pullback.lift
          (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ i.left)
          (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ i.left)
          ((Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) i.left P5O.hom).trans
            ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) (Over.w i)).trans
              ((Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0).trans
                ((Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1).symm.trans
                  ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ ·) (Over.w i).symm).trans
                    (Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1) i.left
                      P5O.hom).symm))))))
        ((Category.assoc _ (Limits.pullback.fst P5O.hom P5O.hom) P5O.hom).symm.trans
          ((congrArg (· ≫ P5O.hom) (Limits.pullback.lift_fst _ _ _)).trans
            ((Category.assoc (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) i.left P5O.hom).trans
              ((congrArg (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) (Over.w i)).trans
                (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0)))))
    have hi2W55_comp : i2W55.left ≫ cmpW55 = i2 := by
      apply Limits.pullback.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
            (((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ cmp.hom) (Limits.pullback.lift_fst _ _ _)).trans
                (Category.assoc _ i.left cmp.hom))).trans
              (Limits.pullback.lift_fst _ _ _).symm))
      · exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
            (((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ cmp.hom) (Limits.pullback.lift_snd _ _ _)).trans
                (Category.assoc _ i.left cmp.hom))).trans
              (Limits.pullback.lift_snd _ _ _).symm))
    haveI : i2W55.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w i2W55⟩
    haveI : IsProper i2W55.left := by
      haveI : IsProper X2.hom := inferInstance
      haveI : IsSeparated W55.hom := inferInstance
      exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) i2W55.left
        W55.hom inferInstance (by rw [Over.w i2W55]; exact inferInstance)
    -- Step 1: Obtain the incidence scheme `(I, hI, hSmI)` from `line_space`.
    let V0 := Fin 6 → ℂ
    have hV0 : Module.finrank ℂ V0 = 6 := Module.finrank_fin_fun ℂ
    let b0 : Module.Basis (Fin 6) ℂ V0 := Pi.basisFun ℂ (Fin 6)
    let Fsym : SymmetricAlgebra ℂ (Module.Dual ℂ V0) :=
      (SymmetricAlgebra.equivMvPolynomial b0.dualBasis).symm F
    have hFsym_eq : F = SymmetricAlgebra.equivMvPolynomial b0.dualBasis Fsym :=
      ((SymmetricAlgebra.equivMvPolynomial b0.dualBasis).apply_symm_apply F).symm
    have hFsym_ne : Fsym ≠ 0 := fun h => hF (by rw [hFsym_eq, h, map_zero])
    have hFsym_hom : Fsym ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V0) 3 := by
      rw [MvPolynomial.mem_homogeneousSubmodule] at hhom
      have h1 : (SymmetricAlgebra.equivMvPolynomial b0.dualBasis Fsym).IsHomogeneous 3 := by
        rwa [← hFsym_eq]
      exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Module.Dual ℂ V0) b0.dualBasis 3 Fsym).mp h1
    obtain ⟨_, _, _, I, _, _, hI, hSmI⟩ :=
      line_space hV0 Fsym hFsym_hom hFsym_ne b0 F hFsym_eq hF hhom hSmooth Y rfl
    -- Step 2: Evaluation cycle class on `X2` pushes forward to `αCI` on `W55`.
    let S := (representedStableMapHomologyClasses_finite V (e.symm 1)).toFinset
    let X2Stack : HodgeAtoms.Stack.StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨HodgeAtoms.Stack.schemeStack X2.left, schemeStackMap X2.hom⟩
    let hX2 : IsDeligneMumford X2Stack.X ∧
        HodgeAtoms.Stack.dmFiniteTypeProperStacks.IsSeparatedStack X2Stack ∧
        HodgeAtoms.Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack X2Stack :=
      HodgeAtoms.Stack.schemeStackOver_dm_ft X2
    let eX2 := (HodgeAtoms.Stack.exists_addEquiv_chowGroup_schemeStack ℂ X2.left 6).choose
    have hChow : eX2.toAddMonoidHom =
        HodgeAtoms.Stack.chowGroupSchemeStackHom ℂ X2.left (6 : ℤ) :=
      HodgeAtoms.Stack.chowGroupSchemeStackHom_eq_of_compat ℂ X2.left (6 : ℤ)
        eX2.toAddMonoidHom
        (HodgeAtoms.Stack.exists_addEquiv_chowGroup_schemeStack ℂ X2.left (6 : ℤ)).choose_spec
    let αX2 : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X2.left 6) :=
      ∑ β ∈ S,
        let Mβ := HodgeAtoms.Stack.stableMapDMRealization V 2 β
        let hMprop := HodgeAtoms.Stack.stableMapDMRealization_properties.{0} V 2 β
        let hM : IsDeligneMumford Mβ.X ∧
            HodgeAtoms.Stack.dmFiniteTypeProperStacks.IsSeparatedStack Mβ ∧
            HodgeAtoms.Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack Mβ :=
          ⟨hMprop.2.2.2.1, hMprop.2.2.2.2.1, hMprop.2.2.1⟩
        let hEvProper :=
          HodgeAtoms.Stack.properDMStack_hom_isProper hM hX2 hMprop.2.2.2.2.2 (evaluationProductMorphism V 2 β)
        LinearMap.lTensor ℚ eX2.toAddMonoidHom.toIntLinearMap
          (HodgeAtoms.Stack.chowProperPushforward ℂ 6 hM hX2 (evaluationProductMorphism V 2 β) hEvProper
            (HodgeAtoms.Stack.virtualFundamentalClass V 2 β 6))
    have hI' : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ LineIncidence.p5Inc),
        g ≫ LineIncidence.p5OffDiagonal.ι ≫
            Limits.pullback.fst LineIncidence.P5.toBase LineIncidence.P5.toBase =
          projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ LineIncidence.p5OffDiagonal.ι ≫
            Limits.pullback.snd LineIncidence.P5.toBase LineIncidence.P5.toBase =
          projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (LineIncidence.lineCoeff F k) = 0) := by
      intro A _ _ x y hx hy g h1 h2
      simp only [LineIncidence.lineCoeff_def]
      exact hI A x y hx hy g h1 h2
    have hEvalRestr :=
      incidence_correlator_count_evaluation_cycle_restriction F hF hhom hSmooth e I hI'
    have hIncChow :=
      incidence_correlator_count_incidence_chow_class F hF hhom hSmooth I hI hSmI
    let bundle : ℕ → ℕ → TauCeti.AlgebraicGeometry.InvertibleSheaf W55.left :=
      fun r s => bidegreeLineBundle (Spec (CommRingCat.of ℂ)) P5O P5O O1 O1 r s
    let cap (r s : ℕ) {n : ℤ} :
        TauCeti.AlgebraicGeometry.Chow.ChowGroup W55.left (n + 1) →+
          TauCeti.AlgebraicGeometry.Chow.ChowGroup W55.left n :=
      haveI := (bundle r s).property
      HodgeAtoms.Chow.ChowGroup.chernCap ℂ (bundle r s).obj
    let fund : TauCeti.AlgebraicGeometry.Chow.ChowGroup W55.left ((9 : ℤ) + 1) :=
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55.left) ((9 : ℤ) + 1))
    let αCI : TauCeti.AlgebraicGeometry.Chow.ChowGroup W55.left 6 :=
      cap 3 0 (n := 6) (cap 2 1 (n := 7) (cap 1 2 (n := 8) (cap 0 3 (n := 9) fund)))
    have hPushProd0 := hIncChow.2.2 _ hEvalRestr
    have hPushW55 := pushW55_of_pushProd i2 i2W55.left cmpW55 hi2W55_comp _ _ hPushProd0
    -- Step 3: Evaluate `numericalPrimaryCorrelator` on `![γ (5 - a), γ (5 - b)]`.
    let TX2 : TopCat.{0} := TopCat.of (ComplexPoint X2)
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W55)
    let TP : TopCat.{0} := TopCat.of (ComplexPoint P5O)
    let projTop : Fin 2 → (TX2 ⟶ T) := fun j =>
      TopCat.ofHom (Point.continuousMap
        (Over.homMk (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) j)
          (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) j)))
    let extProd := externalCupProduct ℂ 2 projTop
    let comp12 :
        (⨁ r : ℕ, ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
          ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12) :=
      DirectSum.component ℂ ℕ
        (fun r => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 12
    have hSupp := (incidence_correlator_count_degree_one_support F hF hhom hSmooth e).1
    have hTang := degreeOneTangentPairing F hF hhom hSmooth
    have hNumEval :
        HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1) ![γ (5 - a), γ (5 - b)] =
          mixedKroneckerPairing ℂ TX2 12 (comp12 (extProd ![γ (5 - a), γ (5 - b)]))
            (projectiveCycleClass X2 6 αX2) := by
      change (∑ β ∈ S, primaryCorrelator V 2 β) ![γ (5 - a), γ (5 - b)] = _
      rw [MultilinearMap.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β hβS => ?_
      have hdeg1 := hSupp β hβS
      have : IsIntegral V.scheme := V.isIntegral
      have : IsIntegral V.over.left := V.isIntegral
      haveI : IsProjective V.over.hom := V.projective
      haveI : SmoothOfRelativeDimension 4 V.over.hom := by
        change SmoothOfRelativeDimension 4 V.structureMap
        infer_instance
      have hc1 : (HodgeAtoms.tangentFirstChernClass V.over 4).2.2 β = 3 := hTang β hdeg1
      have hD6 : HodgeAtoms.Stack.gwVirtualDimension V 2 β = 6 := by
        rw [HodgeAtoms.Stack.gwVirtualDimension_eq V 4 2 β]
        omega
      have hPair := HodgeAtoms.Stack.primaryCorrelator_eq_pairing V 2 β 6 hD6
        ![γ (5 - a), γ (5 - b)]
      rw [hPair]
      dsimp only [HodgeAtoms.Stack.evaluationCycleClass]
      rw [hChow]
      congr 1
    -- Step 4: Identify `comp12 (extProd ![γ (5 - a), γ (5 - b)])` as pullback of `cup12` along `i2W55`.
    let hP5 : TP.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      changeC TP 2 (hyperplaneClass P5O (𝟙 P5O))
    let H1 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr1)) 2).hom hP5
    let H2 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr2)) 2).hom hP5
    let H1pow := (singularCohomologyCupPower TW H1).1 (5 - a)
    let H2pow := (singularCohomologyCupPower TW H2).1 (5 - b)
    let cup12 : (TopCat.of (ComplexPoint W55)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12 :=
      TW.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 (by omega) H1pow H2pow
    -- First show `P = (singularCohomologyMap (complexAnalytification.map i) 2).hom hP5`.
    have hChangeNat : ∀ {A B : TopCat.{0}} (g : A ⟶ B)
        (x : B.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
        (TopCat.singularCohomologyMap g 2).hom (changeC B 2 x) =
          changeC A 2 ((TopCat.singularCohomologyMap g 2).hom x) := by
      intro A B g x
      have hB : changeC B 2 x = HodgeAtoms.rationalToComplexCohomology B 2 x :=
        (HodgeAtoms.rationalToComplexCohomology_apply B 2 x).symm
      have hA : changeC A 2 ((TopCat.singularCohomologyMap g 2).hom x) =
          HodgeAtoms.rationalToComplexCohomology A 2
            ((TopCat.singularCohomologyMap g 2).hom x) :=
        (HodgeAtoms.rationalToComplexCohomology_apply A 2 _).symm
      rw [hB, hA]
      exact HodgeAtoms.ChernPairing.changeQC_naturality_two g x
    have hP_pull : P = (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap i)) 2).hom hP5 := by
      haveI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
      let g : T ⟶ TP := TopCat.ofHom (Point.continuousMap i)
      change changeC T 2 (hyperplaneClass Y i) = (TopCat.singularCohomologyMap g 2).hom hP5
      rw [hChangeNat g]
      congr 1
      have hSepP5 : P5O.left.IsSeparated := by
        rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from P5O.hom]; infer_instance
      have hSepY : Y.left.IsSeparated := by
        rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]; infer_instance
      haveI : T2Space (ComplexPoint P5O) := inferInstance
      haveI : SecondCountableTopology (ComplexPoint P5O) :=
        ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5O)
      haveI : T2Space (ComplexPoint Y) := inferInstance
      haveI : SecondCountableTopology (ComplexPoint Y) :=
        ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
      have hP5_chern : hyperplaneClass P5O (𝟙 P5O) =
          (integralCoefficientMap TP 2).hom
            ((cochainModelComparison ℤ TP 2).hom
              (algebraicLineBundleFirstChernClass P5O 5
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1))) :=
        rationalFirstChern_eq_of_constantDimension P5O 5 hSepP5 _
      have hY_chern : hyperplaneClass Y i =
          (integralCoefficientMap T 2).hom
            ((cochainModelComparison ℤ T 2).hom
              (algebraicLineBundleFirstChernClass Y 4
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj O1))) :=
        rationalFirstChern_eq_of_constantDimension Y 4 hSepY _
      rw [hP5_chern, hY_chern]
      have hnat := integralCoefficientMap_cochainModelComparison_natural 2 g
        (algebraicLineBundleFirstChernClass P5O 5
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1))
      refine Eq.trans ?_ hnat
      congr 2
      have hg : g = TopCat.ofHom (Point.continuousMap i) := rfl
      rw [hg, algebraicLineBundleFirstChernClass_pullback Y P5O 4 5 i
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1)]
      have hIso : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 P5O.left)).obj O1)).obj ≅
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj O1).obj :=
        (Scheme.Modules.pullback i.left).mapIso ((Scheme.Modules.pullbackId P5O.left).app O1.obj)
      exact (algebraicLineBundleFirstChernClass_of_iso Y 4 ⟨hIso⟩).symm
    -- Show `comp12 (extProd ![γ (5 - a), γ (5 - b)]) = (singularCohomologyMap (TopCat.ofHom (Point.continuousMap i2W55)) 12).hom cup12`.
    have hExtEq :
        comp12 (extProd ![γ (5 - a), γ (5 - b)]) =
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap i2W55)) 12).hom cup12 := by
      have hfac0 : projTop 0 ≫ TopCat.ofHom (Point.continuousMap i) =
          TopCat.ofHom (Point.continuousMap i2W55) ≫
            TopCat.ofHom (Point.continuousMap pr1) := by
        dsimp only [projTop]
        rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
        change TopCat.ofHom (Point.continuousMap
          ((Over.homMk (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0)
            (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0)) ≫ i)) =
          TopCat.ofHom (Point.continuousMap (i2W55 ≫ pr1))
        have hm0 : (Over.homMk (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 0)
            (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0)) ≫ i =
            i2W55 ≫ pr1 := by
          apply Over.OverMorphism.ext
          exact (Limits.pullback.lift_fst _ _ _).symm
        rw [hm0]
      have hfac1 : projTop 1 ≫ TopCat.ofHom (Point.continuousMap i) =
          TopCat.ofHom (Point.continuousMap i2W55) ≫
            TopCat.ofHom (Point.continuousMap pr2) := by
        dsimp only [projTop]
        rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
        change TopCat.ofHom (Point.continuousMap
          ((Over.homMk (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1)
            (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1)) ≫ i)) =
          TopCat.ofHom (Point.continuousMap (i2W55 ≫ pr2))
        have hm1 : (Over.homMk (Limits.WidePullback.π (fun _ : Fin 2 => V.over.hom) 1)
            (Limits.WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1)) ≫ i =
            i2W55 ≫ pr2 := by
          apply Over.OverMorphism.ext
          exact (Limits.pullback.lift_snd _ _ _).symm
        rw [hm1]
      have hPull0 : (TopCat.singularCohomologyMap (projTop 0) 2).hom P =
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap i2W55)) 2).hom H1 := by
        rw [hP_pull]
        have hL : (TopCat.singularCohomologyMap (projTop 0) 2).hom
              ((TopCat.singularCohomologyMap
                (TopCat.ofHom (Point.continuousMap i)) 2).hom hP5) =
            (TopCat.singularCohomologyMap
              (projTop 0 ≫ TopCat.ofHom (Point.continuousMap i)) 2).hom hP5 := by
          rw [TopCat.singularCohomologyMap_comp (projTop 0)
            (TopCat.ofHom (Point.continuousMap i)) 2]
          rfl
        have hR : (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap i2W55)) 2).hom
              ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr1)) 2).hom hP5) =
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap i2W55) ≫
                TopCat.ofHom (Point.continuousMap pr1)) 2).hom hP5 := by
          rw [TopCat.singularCohomologyMap_comp
            (TopCat.ofHom (Point.continuousMap i2W55))
            (TopCat.ofHom (Point.continuousMap pr1)) 2]
          rfl
        exact hL.trans ((congrArg
          (fun m : TX2 ⟶ TP => (TopCat.singularCohomologyMap m 2).hom hP5) hfac0).trans hR.symm)
      have hPull1 : (TopCat.singularCohomologyMap (projTop 1) 2).hom P =
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap i2W55)) 2).hom H2 := by
        rw [hP_pull]
        have hL : (TopCat.singularCohomologyMap (projTop 1) 2).hom
              ((TopCat.singularCohomologyMap
                (TopCat.ofHom (Point.continuousMap i)) 2).hom hP5) =
            (TopCat.singularCohomologyMap
              (projTop 1 ≫ TopCat.ofHom (Point.continuousMap i)) 2).hom hP5 := by
          rw [TopCat.singularCohomologyMap_comp (projTop 1)
            (TopCat.ofHom (Point.continuousMap i)) 2]
          rfl
        have hR : (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap i2W55)) 2).hom
              ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap pr2)) 2).hom hP5) =
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap i2W55) ≫
                TopCat.ofHom (Point.continuousMap pr2)) 2).hom hP5 := by
          rw [TopCat.singularCohomologyMap_comp
            (TopCat.ofHom (Point.continuousMap i2W55))
            (TopCat.ofHom (Point.continuousMap pr2)) 2]
          rfl
        exact hL.trans ((congrArg
          (fun m : TX2 ⟶ TP => (TopCat.singularCohomologyMap m 2).hom hP5) hfac1).trans hR.symm)
      exact externalCupProduct_pullback_cup12 projTop
        (TopCat.ofHom (Point.continuousMap i2W55))
        P H1 H2 hPull0 hPull1 a b hab
    -- Step 5: Assemble via naturality, proper pushforward, `chern_pairing_to_chow_degree`, and `bidegree_projection`.
    rw [hNumEval, hExtEq]
    dsimp only [TX2, TW] at *
    have hHom12 : ∀ (x : (TopCat.of (ComplexPoint W55)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12),
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap i2W55)) 12).hom x =
          TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap i2W55)) 12 x := fun x => rfl
    simp only [hHom12]
    rw [mixedKroneckerPairing_naturality ℂ (X := TopCat.of (ComplexPoint X2))
      (Z := TopCat.of (ComplexPoint W55))
      (TopCat.ofHom (Point.continuousMap i2W55)) 12 cup12
      (projectiveCycleClass X2 6 αX2)]
    have hpush := projectiveCycleClass_proper_pushforward X2 W55 i2W55 6 αX2
    have hpush' : projectiveCycleClass W55 (6 : ℤ)
        (TensorProduct.map LinearMap.id
          (HodgeAtoms.Chow.ChowGroup.map ℂ i2W55.left).toIntLinearMap αX2) =
        AlgebraicTopology.Singular.homologyMap ℚ 12
          (TopCat.ofHom (Point.continuousMap i2W55))
          (projectiveCycleClass X2 (6 : ℤ) αX2) := hpush
    dsimp only [αX2]
    rw [← hpush']
    have hPushW55' : TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ i2W55.left).toIntLinearMap αX2 =
        TensorProduct.tmul ℤ (1 : ℚ) αCI := hPushW55
    rw [hPushW55']
    have hChern := incidence_correlator_count_chern_pairing_to_chow_degree a b hab αCI
    rw [hChern]
    exact_mod_cast (incidence_correlator_count_bidegree_projection a b hab).symm
  exact hCountEq
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_nonnegative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.cubic_pointed_line_incidence_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.numerical_divisor_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection_values
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.List

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Fixed-cubic line counts: for a smooth cubic fourfold `X ⊂ P⁵_ℂ` with
hyperplane class `P` (the image under the rational-to-complex coefficient map of
`HodgeAtoms.hyperplaneClass` of the cubic inclusion), the genus-zero primary
Gromov–Witten invariants summed over all homology classes of numerical degree one
satisfy `⟨P,P²,P⁴⟩_{0,3,ℓ} = 18` and `⟨P,P³,P³⟩_{0,3,ℓ} = 45`, hence are rational,
the first positive and the second nonnegative. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts"]
theorem line_counts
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
    ∃ (ℓ : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses V.structureMap),
      ℓ = ((curve_classes F hF hhom hSmooth).2.2.choose).symm 1 ∧ P ≠ 0 ∧
      (HodgeAtoms.numericalPrimaryCorrelator
          V 3 ℓ (fun i =>
            if i = 0 then DirectSum.lof ℂ ℕ _ 2 P
            else if i = 1 then DirectSum.lof ℂ ℕ _ 4 ((HodgeAtoms.singularCohomologyCupPower T P).1 2)
            else DirectSum.lof ℂ ℕ _ 8 ((HodgeAtoms.singularCohomologyCupPower T P).1 4)) = 18 ∧
      HodgeAtoms.numericalPrimaryCorrelator
          V 3 ℓ (fun i =>
            if i = 0 then DirectSum.lof ℂ ℕ _ 2 P
            else if i = 1 then DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)
            else DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)) = 45) ∧
      (∃ two24 two33 : ℚ, two24 = 18 ∧ two33 = 45 ∧ 0 < two24 ∧ 0 ≤ two33 ∧
        ∀ x y : ℚ, (3 * x) * (2 * x + y) * (x + 2 * y) * (3 * y) =
          18 * x ^ 3 * y + 45 * x ^ 2 * y ^ 2 + 18 * x * y ^ 3) := by
  intro Y V T i HQ HC P
  let e := (curve_classes F hF hhom hSmooth).2.2.choose
  have hInc := incidence_nonnegative F hF hhom hSmooth e
  have hUnit : ∀ γ : Fin 2 → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) r),
      HodgeAtoms.numericalPrimaryCorrelator V 3 (e.symm 1)
          (Fin.cases (DirectSum.lof ℂ ℕ _ 2 P) γ) =
        HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1) γ := by
    intro γ
    refine numericalPrimaryCorrelator_divisor_unit V 2 (e.symm 1) P ?_ γ
    intro β hβ
    let : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
    obtain ⟨m, G, hG⟩ := hβ
    have : Smooth Y.hom := hSmooth
    have : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    have : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
    have : IsProper Y.hom := inferInstance
    have : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    have : T2Space (ComplexPoint Y) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
    have : SecondCountableTopology (ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    have h1 := hyperplaneClass_kronecker_eq_chern_pairing Y 4 i β
    have h2 := stableMapPointImageCycle_pairing Y 4
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 5).2) G
    have hz := (congrArg (fun q => q ∈ effectiveNumericalCurveClasses Y.hom) hG).mpr (e.symm 1).2
    have h3 := (curve_classes F hF hhom hSmooth).2.2.choose_spec.1
      (markedMapPointImageCycle Y.hom G.toStableMap.obj) hz
    have h4 : e ⟨_, hz⟩ = 1 :=
      (congrArg e (Subtype.ext hG : (⟨_, hz⟩ : effectiveNumericalCurveClasses Y.hom) =
        e.symm 1)).trans (e.apply_symm_apply 1)
    refine h1.trans ?_
    have h5 : (((TopCat.of (ComplexPoint Y)).integralKronecker 2)
        (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
                (standardProjectiveO1 5).2)))))
        ((HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2) β) = 1 := by
      refine h2.symm.trans ?_
      refine Eq.trans (Eq.symm h3) ?_
      exact_mod_cast h4
    rw [h5]
    norm_num
  have two : ∀ (a b : ℕ) (hab : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)),
      HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1)
        ![DirectSum.lof ℂ ℕ _ (2 * (5 - a)) ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - a)),
          DirectSum.lof ℂ ℕ _ (2 * (5 - b)) ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - b))] =
        ((bidegreeTopIntersection a b (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) : ℤ) : ℂ) := by
    intro a b hab
    obtain ⟨D, hD, h⟩ := hInc a b hab
    obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x D ≠ 0 := by
      by_contra! hz
      exact hD (MvPolynomial.funext (by simpa using hz))
    let M : Matrix (Fin (a + 1)) (Fin 6) ℂ := fun p q => x (Sum.inl (p, q))
    let N : Matrix (Fin (b + 1)) (Fin 6) ℂ := fun p q => x (Sum.inr (p, q))
    have hev : Sum.elim (fun p : Fin (a + 1) × Fin 6 => M p.1 p.2)
        (fun p : Fin (b + 1) × Fin 6 => N p.1 p.2) = x := by
      ext (⟨p, q⟩ | ⟨p, q⟩) <;> rfl
    obtain ⟨-, -, h1, h2⟩ := h M N (by rwa [hev])
    rw [h2] at h1
    exact h1.symm
  have h18 : HodgeAtoms.numericalPrimaryCorrelator
          V 3 (e.symm 1) (fun i =>
            if i = 0 then DirectSum.lof ℂ ℕ _ 2 P
            else if i = 1 then DirectSum.lof ℂ ℕ _ 4 ((HodgeAtoms.singularCohomologyCupPower T P).1 2)
            else DirectSum.lof ℂ ℕ _ 8 ((HodgeAtoms.singularCohomologyCupPower T P).1 4)) = 18 := by
    have hf : (fun i : Fin 3 =>
        if i = 0 then DirectSum.lof ℂ ℕ (fun r ↦ ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) r)) 2 P
        else if i = 1 then DirectSum.lof ℂ ℕ _ 4 ((HodgeAtoms.singularCohomologyCupPower T P).1 2)
        else DirectSum.lof ℂ ℕ _ 8 ((HodgeAtoms.singularCohomologyCupPower T P).1 4)) =
        Fin.cases (DirectSum.lof ℂ ℕ _ 2 P)
          ![DirectSum.lof ℂ ℕ _ 4 ((HodgeAtoms.singularCohomologyCupPower T P).1 2),
            DirectSum.lof ℂ ℕ _ 8 ((HodgeAtoms.singularCohomologyCupPower T P).1 4)] := by
      funext i
      fin_cases i <;> rfl
    refine (congrArg (fun m => HodgeAtoms.numericalPrimaryCorrelator V 3 (e.symm 1) m) hf).trans
      ((hUnit _).trans ?_)
    have h := two 3 1 (Or.inl ⟨rfl, rfl⟩)
    have hv : bidegreeTopIntersection 3 1 (by norm_num) = 18 := bidegreeTopIntersection_values.1
    rw [hv] at h
    exact h.trans (by norm_num)
  have h45 : HodgeAtoms.numericalPrimaryCorrelator
          V 3 (e.symm 1) (fun i =>
            if i = 0 then DirectSum.lof ℂ ℕ _ 2 P
            else if i = 1 then DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)
            else DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)) = 45 := by
    have hf : (fun i : Fin 3 =>
        if i = 0 then DirectSum.lof ℂ ℕ (fun r ↦ ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) r)) 2 P
        else if i = 1 then DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)
        else DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)) =
        Fin.cases (DirectSum.lof ℂ ℕ _ 2 P)
          ![DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3),
            DirectSum.lof ℂ ℕ _ 6 ((HodgeAtoms.singularCohomologyCupPower T P).1 3)] := by
      funext i
      fin_cases i <;> rfl
    refine (congrArg (fun m => HodgeAtoms.numericalPrimaryCorrelator V 3 (e.symm 1) m) hf).trans
      ((hUnit _).trans ?_)
    have h := two 2 2 (Or.inr ⟨rfl, rfl⟩)
    have hv : bidegreeTopIntersection 2 2 (by norm_num) = 45 := bidegreeTopIntersection_values.2
    rw [hv] at h
    exact h.trans (by norm_num)
  have hP : P ≠ 0 := by
    intro h0
    have hz := (HodgeAtoms.numericalPrimaryCorrelator V 3 (e.symm 1)).map_coord_zero
      (m := fun i =>
        if i = 0 then DirectSum.lof ℂ ℕ _ 2 P
        else if i = 1 then DirectSum.lof ℂ ℕ _ 4 ((HodgeAtoms.singularCohomologyCupPower T P).1 2)
        else DirectSum.lof ℂ ℕ _ 8 ((HodgeAtoms.singularCohomologyCupPower T P).1 4)) 0
      (by simp [h0])
    rw [h18] at hz
    norm_num at hz
  exact ⟨e.symm 1, rfl, hP, ⟨h18, h45⟩, 18, 45, rfl, rfl, by norm_num, by norm_num,
    fun x y => cubicPointedLineIncidenceProduct x y⟩

end HodgeAtoms

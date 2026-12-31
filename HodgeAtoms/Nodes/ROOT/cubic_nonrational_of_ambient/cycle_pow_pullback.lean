module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.Adjunction
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.Topology.PathComponent
import TauCeti.Topology.Sets.Opens
import TauCeti.Topology.VectorBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Pullback along a morphism over projective space preserves every power of the
hyperplane class. -/
@[blueprint "cubic_cycle_pow_pullback"]
theorem cubicCyclePowPullback
    {V Y : Over (Spec (CommRingCat.of ℂ))} [Smooth V.hom] [Smooth Y.hom]
    {n : ℕ} (f : V ⟶ Y)
    (iV : V ⟶ (standardProjectiveO1 n).1) [IsClosedImmersion iV.left]
    (iY : Y ⟶ (standardProjectiveO1 n).1) [IsClosedImmersion iY.left]
    (hcompat : f.left ≫ iY.left = iV.left) (a : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * a)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y)) (hyperplaneClass Y iY)).1 a) =
      (singularCohomologyCupPower (TopCat.of (ComplexPoint V)) (hyperplaneClass V iV)).1 a := by
  let ftop := TopCat.ofHom (Point.continuousMap f)
  change TopCat.singularCohomologyMap ftop (2 * a)
      ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y)) (hyperplaneClass Y iY)).1 a) =
    (singularCohomologyCupPower (TopCat.of (ComplexPoint V)) (hyperplaneClass V iV)).1 a
  have hhyperplane : TopCat.singularCohomologyMap ftop 2 (hyperplaneClass Y iY) =
      hyperplaneClass V iV := by
    let : IsProper (standardProjectiveO1 n).1.hom := by
      change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
      rw [Proj.toSpecCoeff_def]
      exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
    let : IsProper V.hom := by
      rw [← Over.w iV]
      infer_instance
    let : IsProper Y.hom := by
      rw [← Over.w iY]
      infer_instance
    have hVSeparated : V.left.IsSeparated := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from V.hom]
      infer_instance
    have hYSeparated : Y.left.IsSeparated := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
      infer_instance
    let L := (standardProjectiveO1 n).2
    let LV := (InvertibleSheaf.pullback iV.left).obj L
    let LY := (InvertibleSheaf.pullback iY.left).obj L
    let Le := (InvertibleSheaf.pullback f.left).obj LY
    have eL : Le ≅ LV := by
      simpa only [Le, LV, LY, Functor.comp_obj, hcompat] using
        (InvertibleSheaf.pullbackComp f.left iY.left).app L
    obtain ⟨hT2V, _, _, _, cV, cY, hVloc, hYloc, _, _, _, hPull⟩ :=
      analytic_pullback_chern_class V Y f LY
    let rationalize (X : Over (Spec (CommRingCat.of ℂ)))
        (c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2) :=
      (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom c)
    have hCV : rationalAlgebraicLineBundleFirstChernClass V hVSeparated Le =
        rationalize V cV := by
      have hglue := rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique V hVSeparated Le
      apply hglue.unique (Classical.choose_spec hglue.exists)
      intro m U d hc _ _ hr j
      let : SmoothOfRelativeDimension (d j) ((U j).ι ≫ V.hom) := hr j
      dsimp only [rationalize]
      rw [← integralCoefficientMap_cochainModelComparison_natural 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion V (U j)))) cV,
        (hVloc (U j) (hc j) (d j)).1]
    have hCY : rationalAlgebraicLineBundleFirstChernClass Y hYSeparated LY =
        rationalize Y cY := by
      have hglue := rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hYSeparated LY
      apply hglue.unique (Classical.choose_spec hglue.exists)
      intro m U d hc _ _ hr j
      let : SmoothOfRelativeDimension (d j) ((U j).ι ≫ Y.hom) := hr j
      dsimp only [rationalize]
      rw [← integralCoefficientMap_cochainModelComparison_natural 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U j)))) cY,
        hYloc (U j) (hc j) (d j)]
    let : T2Space (ComplexPoint V) := hT2V
    let : SecondCountableTopology (ComplexPoint V) :=
      generalAnalyticLineBundle_finite_type_second_countable V
    have hLine := rationalAlgebraicLineBundleFirstChernClass_isomorphism_invariance
      V hVSeparated Le LV eL
    rw [hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Y iY,
      hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass V iV]
    rw [← hLine, hCV, hCY]
    exact hPull.symm
  induction a with
  | zero =>
    rw [(singularCohomologyCupPower _ _).2.1, (singularCohomologyCupPower _ _).2.1]
    exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle ftop ℚ
      (𝟙 (ModuleCat.of ℚ ℚ))
  | succ a ih =>
    simp only [singularCohomologyCupPower_succ, ← TopCat.singularCup_naturality, hhyperplane]
    exact congrArg (fun c ↦
      (TopCat.of (ComplexPoint V)).singularCup ℚ (λ_ _).inv (λ_ _).hom
        (2 * a) 2 (2 * (a + 1)) (by omega) c (hyperplaneClass V iV)) ih

end HodgeAtoms

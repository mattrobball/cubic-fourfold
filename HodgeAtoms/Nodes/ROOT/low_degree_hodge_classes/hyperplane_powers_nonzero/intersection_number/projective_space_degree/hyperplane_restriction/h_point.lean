module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Point
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The rational hyperplane class at the point vanishes. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.h_point"]
theorem projectiveHyperplanePoint (m : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    letI (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A d)))
    letI (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A d)).ringCatSheaf)
        (Proj.twistingSheaf (A d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A d) 1)⟩
    let L (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let R := ModuleCat.of ℚ ℚ
    let H (d k : ℕ) := (T d).singularCohomology R ℚ R k
    let h (d : ℕ) : H d 2 :=
      (integralCoefficientMap (T d) 2).hom
        ((cochainModelComparison ℤ (T d) 2).hom
          (sheafSingularComparisonWithChernClass d (P d) (L d).Fiber).2)
    let jScheme : (Y m).left ⟶ (Y (m + 1)).left :=
      Limits.pullback.map
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A m)))
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A (m + 1))))
        (𝟙 _) (ProjectiveSpace.hyperplane m (ULift ℤ)) (𝟙 _)
        (by simp) (Limits.terminal.hom_ext _ _)
    let j : T m ⟶ T (m + 1) :=
      TopCat.ofHom (Point.continuousMap (Over.homMk jScheme (Limits.pullback.lift_fst _ _ _)))
    let pull (k : ℕ) := TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) j k
    let unit (d : ℕ) : H d 0 :=
      TopCat.singularCohomologyZeroOne (k := ℚ) (T d)
    let cup (d p q : ℕ) :=
      (T d).singularCup ℚ (λ_ R).inv (λ_ R).hom p q (p + q) rfl
    h 0 = 0 := by
  let P (d : ℕ) : Type := ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ)))
  let T (d : ℕ) : TopCat := TopCat.of (P d)
  let R := ModuleCat.of ℚ ℚ
  let H (d k : ℕ) := (T d).singularCohomology R ℚ R k
  have hP : Subsingleton (P 0) := by
    constructor
    intro x y
    obtain ⟨v, hx⟩ := AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint x
    obtain ⟨w, hy⟩ := AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint y
    let e : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0 := fun _ => 1
    have he : e ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [e] at this
    have hcoord (v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0) :
        v = v 0 • e := by
      funext i
      fin_cases i
      simp [e, smul_eq_mul]
    have h0 (v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0) (hv : v ≠ 0) :
        v 0 ≠ 0 := by
      intro hv0
      apply hv
      rw [hcoord v]
      simp [hv0, e, smul_eq_mul]
    have hsubv : v = ⟨v.1 0 • e, smul_ne_zero (h0 v.1 v.2) he⟩ :=
      Subtype.ext (hcoord v.1)
    have hsubw : w = ⟨w.1 0 • e, smul_ne_zero (h0 w.1 w.2) he⟩ :=
      Subtype.ext (hcoord w.1)
    rw [← hx, ← hy]
    change (fun z : {v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0 // v ≠ 0} =>
      AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint z.1 z.2) v =
      (fun z : {v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0 // v ≠ 0} =>
      AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint z.1 z.2) w
    rw [hsubv, hsubw]
    change AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint (v.1 0 • e) _ =
      AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint (w.1 0 • e) _
    calc
      _ = AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint e he :=
        AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint_smul e he _ (h0 v.1 v.2)
      _ = _ := (AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint_smul e he _
        (h0 w.1 w.2)).symm
  have hne : Nonempty (P 0) := by
    let e : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace 0 := fun _ => 1
    have he : e ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [e] at this
    exact ⟨AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint e he⟩
  letI : Inhabited (P 0) := ⟨Classical.choice hne⟩
  letI : Unique (P 0) := ⟨inferInstance, fun a => hP.elim a default⟩
  have hz : CategoryTheory.Limits.IsZero (H 0 2) := by
    exact TauCeti.isZero_singularCohomology_point (R := R) (k := ℚ) (M := R)
      (X := T 0) (n := 2) (by norm_num)
  exact (ModuleCat.subsingleton_of_isZero hz).elim _ _

end HodgeAtoms

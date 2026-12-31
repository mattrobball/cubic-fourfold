module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback"]
theorem algebraicLineBundleFirstChernClass_pullback
    (X Y : Over (Spec ↧ℂ)) (e d : ℕ)
    [SmoothOfRelativeDimension e X.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (f : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f))
        (algebraicLineBundleFirstChernClass Y d L) =
      algebraicLineBundleFirstChernClass X e
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) := by
  classical
  letI : (generalAnalyticLineBundle X
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).IsContMDiff
      𝓘(ℂ, Fin e → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).1 e
  letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  letI : ContMDiffVectorBundle ω ℂ
      ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
        (generalAnalyticLineBundle Y L).Fiber)
      𝓘(ℂ, Fin e → ℂ) :=
    (algebraicLineBundleCore_isHolomorphic Y L).2 X f e
  obtain ⟨e_fib, Φ, _, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso X Y f L
  have h1 : integralFirstChernClass e (ComplexPoint X)
        (generalAnalyticLineBundle X
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =
      integralFirstChernClass e (ComplexPoint X)
        ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
          (generalAnalyticLineBundle Y L).Fiber) := by
    refine integralFirstChernClass_of_bundleEquiv e (ComplexPoint X) _ _ e_fib ?_
    have hinv := (hΦhol e).2
    refine hinv.congr ?_
    intro q
    exact (hΦsymm q).symm
  let fHol : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (ComplexPoint X) (ComplexPoint Y) ω :=
    ⟨Point.map f, complexPoint_map_contMDiff X Y f e d⟩
  have h2 : integralFirstChernClass e (ComplexPoint X)
        ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
          (generalAnalyticLineBundle Y L).Fiber) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f))
        (integralFirstChernClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber) :=
    integralFirstChernClass_pullback e d (ComplexPoint X) (ComplexPoint Y) fHol
      (generalAnalyticLineBundle Y L).Fiber
  have h12 := h1.trans h2
  unfold algebraicLineBundleFirstChernClass
  exact h12.symm

end HodgeAtoms

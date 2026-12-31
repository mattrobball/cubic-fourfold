module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso_holomorphic_global_inverse
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step of the analytic pullback bundle isomorphism: when the source has constant smooth
relative dimension, fiber equivalences compatible with pullback of algebraic frames induce
holomorphic maps in both directions. -/
@[blueprint "analytic_pullback_bundle_iso_holomorphic_global"]
theorem analytic_pullback_bundle_iso_holomorphic_global
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) :
    let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
    let LB := generalAnalyticLineBundle B M
    let LA := generalAnalyticLineBundle A gM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj
    let N := (Scheme.Modules.pullback g.left).obj M.obj
    let u := (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj
    let coefficient : ∀ (i : t.I) (j : t'.I), Γ(A.left, g.left ⁻¹ᵁ t.X i ⊓ t'.X j) :=
      fun i j =>
        Scheme.Modules.trivializationCoordinate N (t'.iso j)
          (infLERight (g.left ⁻¹ᵁ t.X i) (t'.X j))
          (N.presheaf.map (infLELeft (g.left ⁻¹ᵁ t.X i) (t'.X j)).op
            (u.app (t.X i) (Scheme.Modules.trivializationGenerator M.obj (t.iso i))))
    ∀ (e_fiber : ∀ x : ComplexPoint A,
        LA.Fiber x ≃L[ℂ]
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x),
      (∀ (i : t.I) (j : t'.I) (x : ComplexPoint A),
        Point.map g x ∈ LB.baseSet i → x ∈ LA.baseSet j → ∀ v : ℂ,
        LA.coordChange (LA.indexAt x) j x ((e_fiber x).symm v) =
          Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (coefficient i j) x *
            LB.coordChange (LB.indexAt (Point.map g x)) i (Point.map g x) v) →
      ∀ (e : ℕ) [SmoothOfRelativeDimension e A.hom],
        letI : LA.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic A gM).1 e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 A g e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun p : Bundle.TotalSpace ℂ LA.Fiber =>
            (⟨p.proj, e_fiber p.proj p.snd⟩ :
              Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber))) ∧
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun q : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) =>
            (⟨q.proj, (e_fiber q.proj).symm q.snd⟩ :
              Bundle.TotalSpace ℂ LA.Fiber)) := by
  intro gM LB LA t t' N u coefficient fiber hcoord d smoothA
  have hinv := analytic_pullback_bundle_iso_holomorphic_global_inverse
    A B g M fiber hcoord d
  let E := (Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber
  have hforward := TauCeti.contMDiff_bundle_symm
    (𝕜 := ℂ) (B := ComplexPoint A) (F₁ := ℂ) (F₂ := ℂ)
    (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
    (E₁ := E)
    (E₂ := LA.Fiber) (fun x => (fiber x).symm) hinv
  constructor
  · simpa using hforward
  · exact hinv

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso_holomorphic_open_forward
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The canonical pullback fiber equivalences induce holomorphic total-space maps in both
directions on every open subscheme of constant smooth relative dimension. -/
@[blueprint "analytic_pullback_bundle_iso_holomorphic_open"]
theorem analytic_pullback_bundle_iso_holomorphic_open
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
    ∀ (e_fiber : ∀ x : ComplexPoint A,
        LA.Fiber x ≃L[ℂ]
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x),
      (∀ (x : ComplexPoint A) (v : LA.Fiber x),
        let i := LB.indexAt (Point.map g x)
        let j := LA.indexAt x
        let W := g.left ⁻¹ᵁ t.X i ⊓ t'.X j
        let c := Scheme.Modules.trivializationCoordinate N (t'.iso j)
          (infLERight (g.left ⁻¹ᵁ t.X i) (t'.X j))
          (N.presheaf.map (infLELeft (g.left ⁻¹ᵁ t.X i) (t'.X j)).op
            (u.app (t.X i) (Scheme.Modules.trivializationGenerator M.obj (t.iso i))))
        e_fiber x v = (Point.evaluate W c x)⁻¹ • v) →
      ∀ (U : A.left.Opens) (e : ℕ) [SmoothOfRelativeDimension e (U.ι ≫ A.hom)],
        let AU := ComplexPoint.openScheme A U
        let incU : AU ⟶ A := ComplexPoint.openInclusion A U
        let gU : AU ⟶ B := incU ≫ g
        letI : SmoothOfRelativeDimension e AU.hom :=
          inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ A.hom))
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic A gM).2 AU incU e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 AU gU e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun p : Bundle.TotalSpace ℂ
              ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber) =>
            (⟨p.proj, e_fiber (Point.continuousMap incU p.proj) p.snd⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber))) ∧
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun q : Bundle.TotalSpace ℂ
              ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber) =>
            (⟨q.proj, (e_fiber (Point.continuousMap incU q.proj)).symm q.snd⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber))) := by
  classical
  intro gM LB LA t t' N u e_fiber hcoord U e inst
  let AU := ComplexPoint.openScheme A U
  let incU : AU ⟶ A := ComplexPoint.openInclusion A U
  let gU : AU ⟶ B := incU ≫ g
  letI : ∀ x : ComplexPoint A, TopologicalSpace (LA.Fiber x) :=
    fun x => LA.topologicalSpaceFiber x
  letI : ∀ x : ComplexPoint A, AddCommGroup (LA.Fiber x) :=
    fun x => LA.addCommGroupFiber x
  letI : ∀ x : ComplexPoint A, Module ℂ (LA.Fiber x) :=
    fun x => LA.moduleFiber x
  letI : TopologicalSpace (Bundle.TotalSpace ℂ LA.Fiber) := LA.toTopologicalSpace
  letI : FiberBundle ℂ LA.Fiber := LA.fiberBundle
  letI : VectorBundle ℂ ℂ LA.Fiber := LA.vectorBundle
  letI : ∀ x : ComplexPoint B, TopologicalSpace (LB.Fiber x) :=
    fun x => LB.topologicalSpaceFiber x
  letI : ∀ x : ComplexPoint B, AddCommGroup (LB.Fiber x) :=
    fun x => LB.addCommGroupFiber x
  letI : ∀ x : ComplexPoint B, Module ℂ (LB.Fiber x) :=
    fun x => LB.moduleFiber x
  letI : TopologicalSpace (Bundle.TotalSpace ℂ LB.Fiber) := LB.toTopologicalSpace
  letI : FiberBundle ℂ LB.Fiber := LB.fiberBundle
  letI : VectorBundle ℂ ℂ LB.Fiber := LB.vectorBundle
  letI : SmoothOfRelativeDimension e AU.hom :=
    inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ A.hom))
  letI : ContMDiffVectorBundle ω ℂ
      ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber)
      𝓘(ℂ, Fin e → ℂ) :=
    (algebraicLineBundleCore_isHolomorphic A gM).2 AU incU e
  letI : ContMDiffVectorBundle ω ℂ
      ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber)
      𝓘(ℂ, Fin e → ℂ) :=
    (algebraicLineBundleCore_isHolomorphic B M).2 AU gU e
  letI vectorBundleInc : VectorBundle ℂ ℂ
      ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber) :=
    VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := LA.Fiber)
      (K := C(ComplexPoint AU, ComplexPoint A)) (Point.continuousMap incU)
  letI vectorBundleG : VectorBundle ℂ ℂ
      ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber) :=
    VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := LB.Fiber)
      (K := C(ComplexPoint AU, ComplexPoint B)) (Point.continuousMap gU)
  have hforward :=
    @analytic_pullback_bundle_iso_holomorphic_open_forward A B g M e_fiber hcoord
      (ComplexPoint.openScheme A U) (ComplexPoint.openInclusion A U) e
      (inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ A.hom)))
  refine ⟨hforward, ?_⟩
  exact TauCeti.contMDiff_bundle_symm (𝕜 := ℂ) (B := ComplexPoint AU)
    (F₁ := ℂ) (F₂ := ℂ) (n := ω) (IB := 𝓘(ℂ, Fin e → ℂ))
    (E₁ := (Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber)
    (E₂ := (Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber)
    (e := fun x : ComplexPoint AU => e_fiber (Point.continuousMap incU x)) hforward

end HodgeAtoms

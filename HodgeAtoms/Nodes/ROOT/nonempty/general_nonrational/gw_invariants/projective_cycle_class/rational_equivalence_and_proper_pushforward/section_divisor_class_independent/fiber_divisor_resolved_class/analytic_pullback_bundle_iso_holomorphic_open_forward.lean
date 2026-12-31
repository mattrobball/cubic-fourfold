module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The section of the pullback of `M` over `g ⁻¹ᵁ (t.X i) ⊓ t'.X j` that records the
pulled-back `i`-frame of `M` in the `j`-frame of `g^* M`. -/
private def pullbackFrameSection (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I)
    (j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).I) :
    Γ(A.left, g.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X i ⊓
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).X j) :=
  Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback g.left).obj M.obj)
    ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).iso j)
    (infLERight (g.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X i)
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).X j))
    (((Scheme.Modules.pullback g.left).obj M.obj).presheaf.map
      (infLELeft (g.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X i)
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).X j)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj).app
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X i)
        (Scheme.Modules.trivializationGenerator M.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).iso i))))

/-- Its evaluated value at a complex point. -/
private def pullbackFrameCoeff (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I)
    (j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).I)
    (x : ComplexPoint A) : ℂ :=
  Point.evaluate
    (g.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X i ⊓
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).X j)
    (pullbackFrameSection A B g M i j) x

/-- Changing the two frames multiplies the evaluated pulled-back frame coefficient by the
evaluated change of frame, compatibly on both sides. -/
private theorem pullbackFrameCoeff_compat
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
    (i i' : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I)
    (j j' : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).I)
    (x : ComplexPoint A)
    (hi : Point.map g x ∈ (generalAnalyticLineBundle B M).baseSet i)
    (hi' : Point.map g x ∈ (generalAnalyticLineBundle B M).baseSet i')
    (hj : x ∈ (generalAnalyticLineBundle A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).baseSet j)
    (hj' : x ∈ (generalAnalyticLineBundle A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).baseSet j')
    (v : ℂ) :
    (generalAnalyticLineBundle A
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j j' x
      (pullbackFrameCoeff A B g M i j x * v) =
    pullbackFrameCoeff A B g M i' j' x *
      (generalAnalyticLineBundle B M).coordChange i i' (Point.map g x) v := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj
  let N := (Scheme.Modules.pullback g.left).obj M.obj
  let u := (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj
  let U₀ : B.left.Opens := t.X i ⊓ t.X i'
  let A' : A.left.Opens := g.left ⁻¹ᵁ U₀ ⊓ (t'.X j ⊓ t'.X j')
  let hAU : A' ⟶ g.left ⁻¹ᵁ U₀ := homOfLE inf_le_left
  let hAj : A' ⟶ t'.X j := homOfLE (inf_le_right.trans inf_le_left)
  let hAj' : A' ⟶ t'.X j' := homOfLE (inf_le_right.trans inf_le_right)
  let s₀ : Γ(M.obj, U₀) := M.obj.presheaf.map (infLELeft (t.X i) (t.X i')).op
    (Scheme.Modules.trivializationGenerator M.obj (t.iso i))
  let q : Γ(N, A') := N.presheaf.map hAU.op (u.app U₀ s₀)
  simp only [generalAnalyticLineBundle_eq] at hi hi' hj hj'
  have hxA : x ∈ Point.overOpen A' := ⟨⟨hi, hi'⟩, hj, hj'⟩
  have hfx : Point.map g x ∈ Point.overOpen U₀ := ⟨hi, hi'⟩
  have k1 : Point.evaluate A' (Scheme.Modules.trivializationCoordinate N (t'.iso j) hAj q) x =
      Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i)
        (infLELeft (t.X i) (t.X i')) s₀) (Point.map g x) * pullbackFrameCoeff A B g M i j x :=
    evaluate_pullbackFrameCoordinate g M.obj (t.iso i) (infLELeft (t.X i) (t.X i')) s₀
      (t'.iso j) hAU hAj x hxA
  have k1' : Point.evaluate A' (Scheme.Modules.trivializationCoordinate N (t'.iso j') hAj' q) x =
      Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i')
        (infLERight (t.X i) (t.X i')) s₀) (Point.map g x) * pullbackFrameCoeff A B g M i' j' x :=
    evaluate_pullbackFrameCoordinate g M.obj (t.iso i') (infLERight (t.X i) (t.X i')) s₀
      (t'.iso j') hAU hAj' x hxA
  have k2 := evaluate_frameCoordinate_change N (t'.iso j) (t'.iso j') hAj hAj' q x hxA
  have hone : Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i)
      (infLELeft (t.X i) (t.X i')) s₀) (Point.map g x) = 1 := by
    simp only [s₀]
    rw [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator]
    exact (Point.evaluationHom_apply U₀ ⟨_, hfx⟩ 1).symm.trans
      (map_one (Point.evaluationHom U₀ ⟨_, hfx⟩).hom)
  rw [hone, one_mul] at k1
  rw [k1] at k2
  have key := k2.symm.trans k1'
  refine (congrArg (fun T : ℂ →L[ℂ] ℂ => T (pullbackFrameCoeff A B g M i j x * v))
    (generalAnalyticLineBundle_coordChange_eq A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M) j j' x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun T : ℂ →L[ℂ] ℂ => pullbackFrameCoeff A B g M i' j' x * T v)
    (generalAnalyticLineBundle_coordChange_eq B M i i' (Point.map g x))).symm
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * v) key).trans
    ((congrArg (· * v) (mul_comm _ _)).trans (mul_assoc _ _ _)))

/-- The evaluated pulled-back frame coefficient is nonzero on the overlap of the chart
domains. -/
private theorem pullbackFrameCoeff_ne_zero
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I)
    (j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj).I)
    (x : ComplexPoint A)
    (hi : Point.map g x ∈ (generalAnalyticLineBundle B M).baseSet i)
    (hj : x ∈ (generalAnalyticLineBundle A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).baseSet j) :
    pullbackFrameCoeff A B g M i j x ≠ 0 := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj
  let Ω : A.left.Opens := g.left ⁻¹ᵁ t.X i ⊓ t'.X j
  have hpt (q : ↥(Spec ↧ℂ)) : x.left q = x.underlying := by
    have hq : q = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hq]
    rfl
  simp only [generalAnalyticLineBundle_eq] at hi hj
  have hunit := pullbackFrameCoordinate_isUnit x.left g.left M.obj (t.iso i)
    (fun q => by rw [hpt]; exact hi) (t'.iso j)
  have hxΩ : x ∈ Point.overOpen Ω := ⟨hi, hj⟩
  have hbo : x ∈ Point.overOpen (A.left.basicOpen (pullbackFrameSection A B g M i j)) := by
    have hpre : x.left ⁻¹ᵁ A.left.basicOpen (pullbackFrameSection A B g M i j) = x.left ⁻¹ᵁ Ω := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hunit
    let q0 : ↥(Spec ↧ℂ) := IsLocalRing.closedPoint ℂ
    have hq : q0 ∈ x.left ⁻¹ᵁ Ω := by
      change x.left q0 ∈ Ω
      rw [hpt]
      exact hxΩ
    rw [← hpre] at hq
    have hmem : x.left q0 ∈ A.left.basicOpen (pullbackFrameSection A B g M i j) := hq
    rw [hpt] at hmem
    exact hmem
  exact ((Point.mem_overOpen_basicOpen_iff_isUnit_evaluate
    (pullbackFrameSection A B g M i j) x hxΩ).mp hbo).ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- The forward total-space map in the analytic pullback bundle comparison is holomorphic along
every morphism `h : X ⟶ A` whose source `X` is smooth of constant relative dimension
over `Spec ℂ`. -/
@[blueprint "analytic_pullback_bundle_iso_holomorphic_open_forward"]
theorem analytic_pullback_bundle_iso_holomorphic_open_forward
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
      ∀ (X : Over (Spec ↧ℂ)) (h : X ⟶ A) (e : ℕ) [SmoothOfRelativeDimension e X.hom],
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic A gM).2 X h e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 X (h ≫ g) e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun p : Bundle.TotalSpace ℂ
              ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) =>
            (⟨p.proj, e_fiber (Point.continuousMap h p.proj) p.snd⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber))) := by
  classical
  intro gM LB LA t t' N u e_fiber hcoord X h e hsm p₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨Bundle.contMDiffAt_proj (p := p₀), ?_⟩
  let φ : ComplexPoint X → ComplexPoint A :=
    (Point.continuousMap h : ComplexPoint X → ComplexPoint A)
  let ψ : ComplexPoint A → ComplexPoint B :=
    (Point.continuousMap g : ComplexPoint A → ComplexPoint B)
  let χ : ComplexPoint X → ComplexPoint B :=
    (Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B)
  let i₀ := LB.indexAt (χ p₀.proj)
  let j₀ := LA.indexAt (φ p₀.proj)
  -- the source chart's fibre coordinate is smooth at `p₀`
  have hu : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun p : Bundle.TotalSpace ℂ
          ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) =>
        (trivializationAt ℂ
          ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) p₀.proj p).2) p₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.1 (contMDiffAt_id (x := p₀))).2
  -- the frame coefficient, read in the pulled-back frame along `h`, is holomorphic
  have hcoef : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun p : Bundle.TotalSpace ℂ
          ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) =>
        (pullbackFrameCoeff A B g M i₀ j₀ (φ p.proj))⁻¹) p₀ := by
    let a : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
    let W₀ : A.left.Opens := g.left ⁻¹ᵁ t.X i₀ ⊓ t'.X j₀
    let WX : X.left.Opens := h.left ⁻¹ᵁ W₀
    let sX : Γ(X.left, WX) := h.left.app W₀ (pullbackFrameSection A B g M i₀ j₀)
    let V : Opens (ComplexPoint X) := (Opens.map a).obj WX
    let evalMor := exists_pointwiseEvaluationSheafMorphism X e
    have hφe := Classical.choose_spec evalMor
    let raw := ConcreteCategory.hom ((Classical.choose evalMor).hom.app (op WX)) sX
    have hsec : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω (fun z : V => Point.evaluate WX sX z.1) := by
      have hmd : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) (ComplexPoint X) (op V) raw) := by
        simpa [TauCeti.holomorphicStructureSheaf.toFun] using
          (show C^ω⟮𝓘(ℂ, Fin e → ℂ), V; ℂ⟯ from raw).contMDiff
      refine hmd.congr ?_
      intro z
      exact (hφe WX sX z.1 z.2).symm
    have hvalAll : ∀ z : ComplexPoint X,
        pullbackFrameCoeff A B g M i₀ j₀ (φ z) = Point.evaluate WX sX z := by
      intro z
      rw [show pullbackFrameCoeff A B g M i₀ j₀ (φ z) =
        Point.evaluate W₀ (pullbackFrameSection A B g M i₀ j₀) (Point.map h z) from rfl,
        Point.evaluate_map h W₀ (pullbackFrameSection A B g M i₀ j₀) z]
    have hp₀W₀ : φ p₀.proj ∈ Point.overOpen W₀ := by
      have hm1 : χ p₀.proj ∈ LB.baseSet i₀ := LB.mem_baseSet_at _
      have hm2 : φ p₀.proj ∈ LA.baseSet j₀ := LA.mem_baseSet_at _
      simp only [LB, LA, generalAnalyticLineBundle_eq] at hm1 hm2
      exact ⟨hm1, hm2⟩
    have hp₀V : p₀.proj ∈ V := by
      show Point.underlying p₀.proj ∈ WX
      rw [Scheme.Hom.mem_preimage, ← Point.underlying_map h p₀.proj]
      exact hp₀W₀
    have hsub : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
        (fun p : Bundle.TotalSpace ℂ
            ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) =>
          Point.evaluate WX sX p.proj) p₀ :=
      ((contMDiffAt_subtype_iff (x := ⟨p₀.proj, hp₀V⟩)
          (f := fun z : ComplexPoint X => Point.evaluate WX sX z)).mp
        (hsec.contMDiffAt (x := ⟨p₀.proj, hp₀V⟩))).comp p₀
        (Bundle.contMDiffAt_proj (p := p₀))
    have hnez : Point.evaluate WX sX p₀.proj ≠ 0 := by
      rw [← hvalAll p₀.proj]
      exact pullbackFrameCoeff_ne_zero A B g M i₀ j₀ (φ p₀.proj)
        (LB.mem_baseSet_at _) (LA.mem_baseSet_at _)
    exact (hsub.inv₀ hnez).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by
        show (pullbackFrameCoeff A B g M i₀ j₀ (φ p.proj))⁻¹ =
          (Point.evaluate WX sX p.proj)⁻¹
        rw [hvalAll p.proj])
  -- the fibre formula (kept in the smul form of the hypothesis)
  have hcf : ∀ (x : ComplexPoint A) (v : LA.Fiber x),
      e_fiber x v =
        (pullbackFrameCoeff A B g M (LB.indexAt (Point.map g x)) (LA.indexAt x) x)⁻¹ • v :=
    fun x v => hcoord x v
  refine (hcoef.mul hu).congr_of_eventuallyEq ?_
  have hp₁ : φ p₀.proj ∈ LA.baseSet j₀ := LA.mem_baseSet_at _
  have hp₂ : χ p₀.proj ∈ LB.baseSet i₀ := LB.mem_baseSet_at _
  have hprojca : ContinuousAt (fun p : Bundle.TotalSpace ℂ
      ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) => p.proj) p₀ :=
    (Bundle.contMDiffAt_proj (F := ℂ)
      (E := (Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber)
      (IB := 𝓘(ℂ, Fin e → ℂ)) (n := ω) (p := p₀)).continuousAt
  have hntgt : (fun p : Bundle.TotalSpace ℂ
      ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) => χ p.proj) ⁻¹'
      (LB.baseSet i₀) ∈ nhds p₀ :=
    (((map_continuous (Point.continuousMap (h ≫ g))).continuousAt).comp'
      hprojca).preimage_mem_nhds ((LB.isOpen_baseSet i₀).mem_nhds hp₂)
  have hnsrc : (fun p : Bundle.TotalSpace ℂ
      ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber) => φ p.proj) ⁻¹'
      (LA.baseSet j₀) ∈ nhds p₀ :=
    (((map_continuous (Point.continuousMap h)).continuousAt).comp'
      hprojca).preimage_mem_nhds ((LA.isOpen_baseSet j₀).mem_nhds hp₁)
  filter_upwards [hntgt, hnsrc] with p hpT hpS
  -- indices at the moving point
  have hpoint :
      (trivializationAt ℂ
          ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber)
        p₀.proj
        (⟨p.proj, e_fiber (Point.continuousMap h p.proj) p.snd⟩ :
          Bundle.TotalSpace ℂ
            ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber))).2 =
      (pullbackFrameCoeff A B g M i₀ j₀ (Point.continuousMap h p.proj))⁻¹ *
        (trivializationAt ℂ
            ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber)
          p₀.proj p).2 := by
    let x := Point.continuousMap h p.proj
    let i₁ := LB.indexAt (Point.map g x)
    let j₁ := LA.indexAt x
    set w : ℂ := p.snd
    -- both sides in coordinate form
    have hL : (trivializationAt ℂ
          ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber)
        p₀.proj
        (⟨p.proj, e_fiber x w⟩ :
          Bundle.TotalSpace ℂ
            ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber))).2 =
        LB.coordChange i₁ i₀ (Point.map g x) (e_fiber x w) := by
      rw [show trivializationAt ℂ
          ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber)
        p₀.proj = (LB.localTriv i₀).pullback
          (Point.continuousMap (h ≫ g)) from rfl,
        Bundle.Trivialization.pullback_apply,
        show Bundle.Pullback.lift
            (Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B)
            (⟨p.proj, e_fiber x w⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap (h ≫ g) : ComplexPoint X → ComplexPoint B) *ᵖ LB.Fiber)) =
          ⟨Point.map g x, e_fiber x w⟩ from rfl,
        VectorBundleCore.localTriv_apply]
    have hR : (trivializationAt ℂ
          ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber)
        p₀.proj p).2 = LA.coordChange j₁ j₀ x w := by
      rw [show trivializationAt ℂ
          ((Point.continuousMap h : ComplexPoint X → ComplexPoint A) *ᵖ LA.Fiber)
        p₀.proj = (LA.localTriv j₀).pullback
          (Point.continuousMap h) from rfl,
        Bundle.Trivialization.pullback_apply,
        show Bundle.Pullback.lift
            (Point.continuousMap h : ComplexPoint X → ComplexPoint A) p = ⟨x, w⟩ from rfl,
        VectorBundleCore.localTriv_apply]
    rw [hL, hR]
    -- the compatibility identity, applied to the value of `e_fiber`
    have hm1 : Point.map g x ∈ LB.baseSet i₁ := LB.mem_baseSet_at _
    have hm2 : Point.map g x ∈ LB.baseSet i₀ := by
      rwa [show Point.map g x = χ p.proj from rfl]
    have hm3 : x ∈ LA.baseSet j₁ := LA.mem_baseSet_at _
    have hm4 : x ∈ LA.baseSet j₀ := hpS
    have hne₁ : pullbackFrameCoeff A B g M i₁ j₁ x ≠ 0 :=
      pullbackFrameCoeff_ne_zero A B g M i₁ j₁ x hm1 hm3
    have hne₀ : pullbackFrameCoeff A B g M i₀ j₀ x ≠ 0 :=
      pullbackFrameCoeff_ne_zero A B g M i₀ j₀ x hm2 hm4
    have hc' := pullbackFrameCoeff_compat A B g M i₁ i₀ j₁ j₀ x hm1 hm2 hm3 hm4 w
    have hcM : pullbackFrameCoeff A B g M i₁ j₁ x *
          ((generalAnalyticLineBundle A
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j₁ j₀ x
            w) =
        pullbackFrameCoeff A B g M i₀ j₀ x *
          (generalAnalyticLineBundle B M).coordChange i₁ i₀ (Point.map g x) w := by
      have h2 : pullbackFrameCoeff A B g M i₁ j₁ x *
          ((generalAnalyticLineBundle A
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j₁ j₀ x
            w) =
          (pullbackFrameCoeff A B g M i₁ j₁ x) •
          ((generalAnalyticLineBundle A
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j₁ j₀ x
            w) := smul_eq_mul _ _
      rw [h2, ← map_smul ((generalAnalyticLineBundle A
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j₁ j₀ x)
          (pullbackFrameCoeff A B g M i₁ j₁ x) w, smul_eq_mul, hc']
    have hC2 : (generalAnalyticLineBundle B M).coordChange i₁ i₀ (Point.map g x) p.snd
        = (pullbackFrameCoeff A B g M i₀ j₀ x)⁻¹ *
          (pullbackFrameCoeff A B g M i₁ j₁ x *
            (generalAnalyticLineBundle A
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).coordChange j₁ j₀ x
              p.snd) := by
      rw [hcM, ← mul_assoc, inv_mul_cancel₀ hne₀, one_mul]
    rw [hcf x p.snd, map_smul, smul_eq_mul, hC2, ← mul_assoc, mul_mul_mul_comm,
      inv_mul_cancel₀ hne₁, one_mul]
  exact hpoint

end HodgeAtoms

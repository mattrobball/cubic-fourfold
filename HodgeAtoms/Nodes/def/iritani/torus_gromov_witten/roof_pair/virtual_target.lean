module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.strong_slice
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.square.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.strong_relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- The change of target of stable maps along a cartesian square with smooth base map: a
transformation of the families such that every flat map of their test stacks that carries one
family to the other over the base map pulls the virtual class back to the virtual class. -/
theorem stableMapVirtualClass_targetChange {B B' : Scheme.{0}}
    (Y : Over B) (Y' : Over B') (b : B' ⟶ B) (u : Y'.left ⟶ Y.left)
    (sq : IsPullback u Y'.hom Y.hom b) (n : ℕ) [Smooth Y.hom] [Smooth Y'.hom] [Smooth b]
    (w : B ⟶ SpecC) (w' : B' ⟶ SpecC) (hw : b ≫ w = w') :
    let P := stableMapObjectProperty Y'.hom n
    let Q := stableMapObjectProperty Y.hom n
    let A := stableMapSlicePseudofunctor Y'.hom n
    let D := stableMapSlicePseudofunctor Y.hom n
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∃ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) ∧
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      ∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y'.hom (X.obj x).base.hom ≫ u) ∧
      ∀ (curveDim curveDim' : ℤ)
    {X X' base base' : StackOver SpecC} {e₀ e₀' : ℤ} {r₁ r₀ s₁ s₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap w⟩ e₀)
    (smooth : SmoothAlgebraicStackOfDimension base e₀)
    (hX' : IsSeparatedDMFiniteType X')
    (hB' : SmoothAlgebraicStackOfDimension ⟨schemeStack B', schemeStackMap w'⟩ e₀')
    (smooth' : SmoothAlgebraicStackOfDimension base' e₀')
    (p : StackOver.Hom X ⟨schemeStack B, schemeStackMap w⟩) (p₁ : StackOver.Hom X base)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) p₁.left hX.1 smooth.1)
    (p' : StackOver.Hom X' ⟨schemeStack B', schemeStackMap w'⟩) (p₂ : StackOver.Hom X' base')
    (E₂ : RelativePerfectObstructionTheory (X := X'.X) (Y := base'.X) p₂.left hX'.1 smooth'.1)
    (H₁ : BehrendFantechiConeWitness hX smooth p₁ E₁ r₁ r₀)
    (H₂ : BehrendFantechiConeWitness hX' smooth' p₂ E₂ s₁ s₀)
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
    (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
    (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
    (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B'))
    (τ : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left s)
    (l : (τ.left ≫ Φ₁ : X'.X.toSchPseudofunctor ⟶ sliceExtension D) ≅ Φ₂ ≫ α)
    (t : (τ.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
      p'.left ≫ schemeStackMap b)
    (sqT : IsTwoCartesianWithCell p.left (schemeStackMap b) τ.left p'.left t)
    (degree : e₀ + s = e₀') (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁),
  let moduli : StackOver B := ⟨X.X, p.left⟩
  let moduli' : StackOver B' := ⟨X'.X, p'.left⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
  let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
  let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
  IsStableMapSquareObstructionArrow Y n curveDim moduli Φ₁ p₀₁ mp₁ hBG hBS hCG hCS
    (base := base) hX.1 smooth.1 p₁.left E₁ →
  IsStableMapSquareObstructionArrow Y' n curveDim' moduli' Φ₂ p₀₂ mp₂ hBG' hBS' hCG' hCS'
    (base := base') hX'.1 smooth'.1 p₂.left E₂ →
  rationalChowReindex (X := X'.X) (show e₀ + (r₀ : ℤ) - r₁ + s = e₀' + s₀ - s₁ by omega)
    (rationalChowFlatPullback hX' hX τ flat s pure _ (behrendFantechiVirtualClass hX smooth p₁ E₁ H₁)) =
    behrendFantechiVirtualClass hX' smooth' p₂ E₂ H₂ := by
  obtain ⟨α, hα, hrel⟩ := stableMapStrongBaseChange_relative Y Y' b u sq n
  refine ⟨α, hα, ?_⟩
  intro curveDim curveDim' X X' base base' e₀ e₀' r₁ r₀ s₁ s₀ s hX hB smooth hX' hB' smooth'
    p p₁ E₁ p' p₂ E₂ H₁ H₂ Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ hBG hBS hCG hCS hBG' hBS' hCG' hCS'
    τ flat pure l t sqT degree hd moduli moduli' BB pp₁ CC qq BB' pp₂ CC' qq' ha₁ ha₂
  let j : StackOver.Hom ⟨schemeStack B', schemeStackMap w'⟩ ⟨schemeStack B, schemeStackMap w⟩ :=
    Over.homMk (schemeStackMap b) (by
      change (schemeStackMap b).vcomp (schemeStackMap w) = schemeStackMap w'
      rw [← schemeStackMap_comp_eq, hw])
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap b) :=
    isRepresentableWith_flat_of_smooth (schemeStackMap_isRepresentableWith_smooth b)
  exact IsStableMapSquareObstructionArrow.virtualClass_eq_of_relative_square Y n curveDim
    (schemeStackMap w) Y' curveDim' (schemeStackMap w') hX hB smooth hX' hB' smooth'
    p p₁ E₁ p' p₂ E₂ H₁ H₂ Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ hBG hBS hCG hCS hBG' hBS' hCG' hCS'
    τ flat pure j t hflat sqT degree hd ha₁ ha₂
    (hrel curveDim curveDim' hX' p.left p'.left Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂
      hBG hBS hCG hCS hBG' hBS' hCG' hCS' τ.left l t hflat sqT)

end HodgeAtoms.Stack

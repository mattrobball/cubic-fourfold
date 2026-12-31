module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Let `X` be a complex projective variety, let `ι : V ↪ X` be an integral closed subvariety
of complex dimension `k`, and let `r₁ : Y₁ → V` and `r₂ : Y₂ → V` be projective resolutions
from smooth connected projective `k`-folds. Given a smooth connected projective `k`-fold `W`
and projective birational maps `q₁ : W → Y₁` and `q₂ : W → Y₂` satisfying
`r₁ ∘ q₁ = r₂ ∘ q₂`, the rational singular-homology classes obtained by pushing the
complex-oriented fundamental classes of `Y₁` and `Y₂` along `ι ∘ r₁` and `ι ∘ r₂` are equal in
`H_{2k}(X(ℂ), ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child2"]
theorem resolution_pushforward_eq_of_common_refinement
    (k : ℕ)
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (V : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left]
    (ι : V ⟶ X) [IsClosedImmersion ι.left]
    (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Y₁ Y₂ W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y₁.left] [AlgebraicGeometry.IsIntegral Y₂.left] [AlgebraicGeometry.IsIntegral W.left]
    [ConnectedSpace Y₁.left] [ConnectedSpace Y₂.left] [ConnectedSpace W.left]
    [SmoothOfRelativeDimension k Y₁.hom] [SmoothOfRelativeDimension k Y₂.hom]
    [SmoothOfRelativeDimension k W.hom]
    [IsProjective Y₁.hom] [IsProjective Y₂.hom] [IsProjective W.hom]
    (r₁ : Y₁ ⟶ V) (r₂ : Y₂ ⟶ V)
    [IsProjective r₁.left] [IsProjective r₂.left]
    (hr₁ : Scheme.BirationalOver r₁.left (𝟙 V.left))
    (hr₂ : Scheme.BirationalOver r₂.left (𝟙 V.left))
    (q₁ : W ⟶ Y₁) (q₂ : W ⟶ Y₂)
    [IsProjective q₁.left] [IsProjective q₂.left]
    (hq₁ : Scheme.BirationalOver q₁.left (𝟙 Y₁.left))
    (hq₂ : Scheme.BirationalOver q₂.left (𝟙 Y₂.left))
    (hcomm : q₁ ≫ r₁ = q₂ ≫ r₂) :
    let c₁ := Classical.choose (integral_complex_fundamental_class k Y₁)
    let c₂ := Classical.choose (integral_complex_fundamental_class k Y₂)
    let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
    let a₁ := ((generalChainCoefficientChange).1 ρ).2.2.2.1
      (TopCat.of (ComplexPoint Y₁)) (2 * k) c₁
    let a₂ := ((generalChainCoefficientChange).1 ρ).2.2.2.1
      (TopCat.of (ComplexPoint Y₂)) (2 * k) c₂
    homologyMap ℚ (2 * k) (complexAnalytification.map (r₁ ≫ ι)) a₁ =
      homologyMap ℚ (2 * k) (complexAnalytification.map (r₂ ≫ ι)) a₂ := by
  classical
  let cW := Classical.choose (integral_complex_fundamental_class k W)
  let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
  let aW := ((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint W)) (2 * k) cW
  have hq1 : homologyMap ℚ (2 * k) (complexAnalytification.map q₁) aW =
      ((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₁)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₁)) :=
    proper_birational_fundamental_class k W Y₁ q₁ hq₁
  have hq2 : homologyMap ℚ (2 * k) (complexAnalytification.map q₂) aW =
      ((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₂)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₂)) :=
    proper_birational_fundamental_class k W Y₂ q₂ hq₂
  have hcomm' : complexAnalytification.map (q₁ ≫ r₁ ≫ ι) = complexAnalytification.map (q₂ ≫ r₂ ≫ ι) := by
    have h := congrArg (fun f => complexAnalytification.map (f ≫ ι)) hcomm
    simpa [complexAnalytification.map_comp, Category.assoc] using h
  have step1 : homologyMap ℚ (2 * k) (complexAnalytification.map (r₁ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₁)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₁))) =
      homologyMap ℚ (2 * k) (complexAnalytification.map (q₁ ≫ r₁ ≫ ι)) aW := by
    rw [← hq1]
    simp [homologyMap_comp, complexAnalytification.map_comp, Function.comp_apply, Category.assoc]
    rfl
  have step2 : homologyMap ℚ (2 * k) (complexAnalytification.map (r₂ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₂)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₂))) =
      homologyMap ℚ (2 * k) (complexAnalytification.map (q₂ ≫ r₂ ≫ ι)) aW := by
    rw [← hq2]
    simp [homologyMap_comp, complexAnalytification.map_comp, Function.comp_apply, Category.assoc]
    rfl
  have hmain : homologyMap ℚ (2 * k) (complexAnalytification.map (r₁ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₁)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₁))) =
      homologyMap ℚ (2 * k) (complexAnalytification.map (r₂ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₂)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₂))) := by
    calc
      homologyMap ℚ (2 * k) (complexAnalytification.map (r₁ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₁)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₁)))
          = homologyMap ℚ (2 * k) (complexAnalytification.map (q₁ ≫ r₁ ≫ ι)) aW := step1
      _ = homologyMap ℚ (2 * k) (complexAnalytification.map (q₂ ≫ r₂ ≫ ι)) aW := by rw [hcomm']
      _ = homologyMap ℚ (2 * k) (complexAnalytification.map (r₂ ≫ ι)) (((generalChainCoefficientChange).1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y₂)) (2 * k) (Classical.choose (integral_complex_fundamental_class k Y₂))) := step2.symm
  exact hmain

end HodgeAtoms

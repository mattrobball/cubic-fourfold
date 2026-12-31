module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.api
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_quotient_smooth_dim
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial
open HodgeAtoms.SeidelVarietyHelpers

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

/-- The section over the zero chart is étale by descent along the torus projection. -/
theorem chartZeroSection_etale {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over))
    (he0 : ∀ w : 𝟙_ (Over Sℂ) ⟶
        openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)),
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y 0) ∧
        w ≫ e0.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over)))) :
    Etale (chartZeroSection E e0).left := by
  let Z : Over Sℂ := A1Over ⊗ Y.over
  let p := snd (T₁).X Z
  let f := chartZeroSection E e0
  have : SmoothOfRelativeDimension 1 (T₁).X.hom :=
    Stack.splitTorusGroup_smoothOfRelativeDimension (k := ℂ) 1
  have hp : SmoothOfRelativeDimension 1 p.left := by
    change SmoothOfRelativeDimension 1 (pullback.snd (T₁).X.hom Z.hom)
    infer_instance
  have : Surjective p.left := by
    let i := lift (toUnit Z ≫ η[(T₁).X]) (𝟙 Z)
    have hi : i ≫ p = 𝟙 Z := lift_snd _ _
    have : Surjective (i.left ≫ p.left) := by
      rw [← Over.comp_left, hi, Over.id_left]
      infer_instance
    exact Surjective.of_comp i.left p.left
  have hq : SmoothOfRelativeDimension 1 E.quotient.left :=
    E.quotient_smoothOfRelativeDimension_one
  have hpf : SmoothOfRelativeDimension 1 (p.left ≫ f.left) := by
    have heq := chartZero_quotient_eq E e0 he0
    change _ = p ≫ f at heq
    rw [← Over.comp_left, ← heq, Over.comp_left, Over.comp_left]
    let j := openInclusion (puncturedPlane ⊗ Y.over)
      ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0))
    have : SmoothOfRelativeDimension 0 j.left := by
      change SmoothOfRelativeDimension 0
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)).ι
      infer_instance
    have : SmoothOfRelativeDimension 1 (j.left ≫ E.quotient.left) :=
      smoothOfRelativeDimension_comp 0 1 j.left E.quotient.left
    exact smoothOfRelativeDimension_comp 0 1 e0.inv.left (j.left ≫ E.quotient.left)
  have : Smooth p.left := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (p.left ≫ f.left) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFinitePresentation f.left :=
    LocallyOfFinitePresentation.of_comp_surjective p.left f.left
  exact (Etale.iff_smoothOfRelativeDimension_zero f.left).mpr
    (SmoothOfRelativeDimension.of_comp_surjective (m := 1) (n := 0) p.left f.left)

end HodgeAtoms.SeidelVarietyHelpers

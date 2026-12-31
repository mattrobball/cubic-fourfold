module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.roof_cycles
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.correspondence_class
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Dual classes of two evaluation cycles related by a smooth roof. -/
theorem stageEvaluationCycle_cap_of_roof
    {C C' : Type*} {n s t b b' : ℕ} {Y Y' B B' : TopCat}
    (A : FiniteBorelDescendantStage C n s b Y B)
    (A' : FiniteBorelDescendantStage C' n t b' Y' B')
    (a : C) (a' : C') (k : Fin n → ℕ)
    (R : Over S) (m m' e e' : ℕ)
    [SmoothOfRelativeDimension m A.P.hom] [SmoothOfRelativeDimension m' A'.P.hom]
    [IsSeparated R.hom] [QuasiCompact R.hom] [LocallyOfFiniteType (R.left ↘ S)] [IsLocallyNoetherian R.left]
    (p : R ⟶ A.P) (p' : R ⟶ A'.P) [SmoothOfRelativeDimension e p.left] [SmoothOfRelativeDimension e' p'.left]
    [p.left.IsOver S] [p'.left.IsOver S] [Flat p.left] [Flat p'.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e p.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e' p'.left]
    (σ : A.P ⟶ R) (hσ : σ ≫ p = 𝟙 _)
    {W : StackOver S} (hW : IsSeparatedDMFiniteType W) (hR : IsSeparatedDMFiniteType (Rep R))
    (f : StackOver.Hom W (A.M a)) (hf : IsFlatMorphismDMStacks f.left)
    (hd : IsPureRelativeDimensionDMStacks f.left e)
    (f' : StackOver.Hom W (A'.M a')) (hf' : IsFlatMorphismDMStacks f'.left)
    (hd' : IsPureRelativeDimensionDMStacks f'.left e')
    (w : StackOver.Hom W (Rep R))
    (sq : IsTwoCartesian f.left w.left (A.ev a).left (schemeStackMap p.left))
    (sq' : IsTwoCartesian f'.left w.left (A'.ev a').left (schemeStackMap p'.left))
    (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
    (hr : (stageCappedCycle A a k).1 = (r : ℤ)) (hr' : (stageCappedCycle A' a' k).1 = (r' : ℤ))
    (he : (r' : ℤ) + e' = r + e)
    (hx : rationalChowReindex he (rationalChowFlatPullback hW (A'.hM a') f' hf' e' hd' _
      (hr' ▸ (stageCappedCycle A' a' k).2)) =
      rationalChowFlatPullback hW (A.hM a) f hf e hd _ (hr ▸ (stageCappedCycle A a k).2)) :
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
      stageEvaluationCycle A a k r hr =
        ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (σ ≫ p'))) (2 * c)).hom u)).hom
          (rationalFundamentalClass m A.P) ∧
      stageEvaluationCycle A' a' k r' hr' =
        ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
          (rationalFundamentalClass m' A'.P) := by
  let := A.integral
  let := A'.integral
  let := A.projective
  let := A'.projective
  let := A.noetherian
  let := A'.noetherian
  let := A.finiteType
  let := A'.finiteType
  have pulled := flatPullback_pushforward_eq_of_roof A.P A'.P R p p' e e' (A.hM a) (A'.hM a')
    hW A.hP A'.hP hR (A.ev a) (A.proper a) (A'.ev a') (A'.proper a') f hf hd f' hf' hd' w sq sq'
    _ _ _ _ he hx
  let hC := complexChartTauOrientation m' (ComplexPoint A'.P)
  let : ChartedSpace (Fin (2 * m') → ℝ) (ComplexPoint A'.P) := Classical.choose hC
  obtain ⟨u, hu⟩ := (tauCap_capFundamentalClass_bijective (K := ℚ) _ _ h'
    (Classical.choose (Classical.choose_spec hC))).surjective (stageEvaluationCycle A' a' k r' hr')
  refine ⟨u, ?_, ?_⟩
  · symm
    refine cap_pullback_eq_projectiveCycleClass_of_flatPullback_eq A.P A'.P R m m' e e'
      p p' σ hσ c r r' h h' he _ _ pulled u ?_
    rw [rationalFundamentalClass_eq_coeff m' A'.P]
    exact hu
  · rw [rationalFundamentalClass_eq_coeff m' A'.P]
    exact hu.symm

end HodgeAtoms

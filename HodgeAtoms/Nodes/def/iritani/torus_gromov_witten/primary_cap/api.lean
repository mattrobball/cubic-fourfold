module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.roof_cap.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- For primary insertions equality of the pulled-back virtual classes alone suffices to compare evaluation cycles. -/
theorem stageEvaluationCycle_primary_cap_of_roof
    {C C' : Type*} {n s t b b' : ℕ} {Y Y' B B' : TopCat}
    (A : FiniteBorelDescendantStage C n s b Y B)
    (A' : FiniteBorelDescendantStage C' n t b' Y' B')
    (a : C) (a' : C')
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
    (hr : (stageCappedCycle A a (fun _ => 0)).1 = (r : ℤ)) (hr' : (stageCappedCycle A' a' (fun _ => 0)).1 = (r' : ℤ))
    (he : A'.v a' + t + e' = A.v a + s + e)
    (hx : rationalChowReindex he (rationalChowFlatPullback hW (A'.hM a') f' hf' e' hd' _
      ((Equiv.ofBijective _ (A'.homotopy a')).symm (A'.cone a'))) =
      rationalChowFlatPullback hW (A.hM a) f hf e hd _
        ((Equiv.ofBijective _ (A.homotopy a)).symm (A.cone a))) :
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
      stageEvaluationCycle A a (fun _ => 0) r hr =
        ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (σ ≫ p'))) (2 * c)).hom u)).hom
          (rationalFundamentalClass m A.P) ∧
      stageEvaluationCycle A' a' (fun _ => 0) r' hr' =
        ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
          (rationalFundamentalClass m' A'.P) := by
  let x := (Equiv.ofBijective _ (A.homotopy a)).symm (A.cone a)
  let y := (Equiv.ofBijective _ (A'.homotopy a')).symm (A'.cone a')
  have h₁ : stageCappedCycle A a (fun _ => 0) = ⟨A.v a + s,x⟩ := by
    dsimp only [stageCappedCycle,x]
    simp [List.ofFn_const]
  have h₂ : stageCappedCycle A' a' (fun _ => 0) = ⟨A'.v a' + t,y⟩ := by
    dsimp only [stageCappedCycle,y]
    simp [List.ofFn_const]
  have ha := (congrArg Sigma.fst h₁).symm.trans hr
  have hb := (congrArg Sigma.fst h₂).symm.trans hr'
  change A.v a + s = (r : ℤ) at ha
  change A'.v a' + t = (r' : ℤ) at hb
  have hdim : (r' : ℤ) + e' = r + e := by rw [← ha, ← hb, he]
  refine stageEvaluationCycle_cap_of_roof A A' a a' (fun _ => 0) R m m' e e' p p' σ hσ
    hW hR f hf hd f' hf' hd' w sq sq' c r r' h h' hr hr' hdim ?_
  have aux : ∀ (z : Σ j, rationalChowGroup (A.M a).X j)
      (z' : Σ j, rationalChowGroup (A'.M a').X j),
      z = ⟨A.v a + s,x⟩ → z' = ⟨A'.v a' + t,y⟩ →
      ∀ (i i' : ℤ) (hi : z.1 = i) (hi' : z'.1 = i') (hij : i' + e' = i + e),
        rationalChowReindex hij (rationalChowFlatPullback hW (A'.hM a') f' hf' e' hd' i'
          (hi' ▸ z'.2)) = rationalChowFlatPullback hW (A.hM a) f hf e hd i (hi ▸ z.2) := by
    intro z z' hz hz'
    subst z z'
    intro i i' hi hi' hij
    subst i i'
    exact hx
  exact aux _ _ h₁ h₂ _ _ hr hr' hdim

end HodgeAtoms

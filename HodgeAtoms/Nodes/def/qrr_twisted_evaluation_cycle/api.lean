module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- The twisted evaluation cycle vanishes when the stable-map stack has no points: the twisted
descendant class lies in the Chow group of a stack with no points, where it is zero. -/
@[blueprint "qrr_twisted_evaluation_cycle_eq_zero_of_isEmpty"]
theorem qrrTwistedEvaluationCycle_eq_zero_of_isEmpty
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ)
    (h : IsEmpty (StackPoints (stableMapDMRealization F n β).X)) :
    qrrTwistedEvaluationCycle F W hW V n β b j = 0 := by
  let D : ℤ := gwVirtualDimension F n β
  let M := stableMapDMRealization F n β
  let Fn := schemePower F.over n
  have hFnProps := schemePower_projective_integral F n
  letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
  letI : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
  letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  letI : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
  letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
  have hM := stableMapDMRealization_dm F n β
  have hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
  have hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
  let ev : StackOver.Hom M FnStack := evaluationProductMorphism F n β
  have hEvProper : IsProperMorphismDMStacks hM hFn ev :=
    properDMStack_hom_isProper hM hFn hMprop ev
  have key :
      LinearMap.lTensor ℚ
          (chowGroupSchemeStackHom ℂ Fn.left (D - ∑ i, (b i : ℤ) - (j : ℤ))).toIntLinearMap
        (chowProperPushforward ℂ (D - ∑ i, (b i : ℤ) - (j : ℤ)) hM hFn ev hEvProper
          (qrrTwistingOperation n β W hW V j (D - ∑ i, (b i : ℤ))
            (DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) (D - ∑ i, (b i : ℤ))
              (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
                (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D
                  (virtualFundamentalClass F n β D)))))) = 0 := by
    haveI : IsEmpty (StackPoints M.X) := h
    haveI : Subsingleton (rationalChowGroup M.X (D - ∑ i, (b i : ℤ))) :=
      rationalChowGroup_subsingleton_of_isEmpty M.X _
    have hz :
        (DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) (D - ∑ i, (b i : ℤ)))
          (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D
              (virtualFundamentalClass F n β D))) = 0 :=
      Subsingleton.elim _ _
    simp only [hz, map_zero]
  exact key

end HodgeAtoms

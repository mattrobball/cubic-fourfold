module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.model
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SchemeEtaleZariski
set_option backward.isDefEq.respectTransparency false

/-- Extracting degree m-k after a single index insertion needs only degree m. -/
theorem qrrFlowZero_component (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (V : FiniteLocallyFreeSheaf Y.scheme) (k : ℕ) (m : ℤ) :
    let H := fun d => rationalChowGroup (stableMapDMRealization Y n 0).X d
    let V' := (normalChartEtaleModule Y.scheme).obj V.obj
    let hV := zariskiEtaleModule_isFiniteLocallyFree Y.scheme V
    ∀ x : DirectSum ℤ H, DirectSum.component ℚ ℤ H (m - (k : ℤ))
      (stableMapIndexChernCharacterTotal n 0 V' hV k x) =
      stableMapIndexChernCharacter n 0 V' hV k m (DirectSum.component ℚ ℤ H m x) := by
  intro H V' hV x
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of d y =>
    change DirectSum.component ℚ ℤ H (m - (k : ℤ))
      (stableMapIndexChernCharacterTotal n 0 V' hV k (DirectSum.lof ℚ ℤ H d y)) =
      stableMapIndexChernCharacter n 0 V' hV k m
        (DirectSum.component ℚ ℤ H m (DirectSum.lof ℚ ℤ H d y))
    rw [stableMapIndexChernCharacterTotal_lof]
    by_cases h : d = m
    · subst d
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, dite_eq_right (show d - (k : ℤ) ≠ m - (k : ℤ) by omega),
        DirectSum.component.of, dite_eq_right h, map_zero]

/-- Evaluation pushforward moves a degree-zero index insertion to the corresponding
factor of the target product. -/
theorem qrrFlowZero_evalPush (Y : SmoothProjectiveComplexVariety) (n : ℕ) (i : Fin n)
    (V : FiniteLocallyFreeSheaf Y.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule Y.scheme).obj V.obj) :
    let M := stableMapDMRealization Y n 0
    let hM := stableMapDMRealization_dm Y n 0
    let T := schemePower Y.over n
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let ev : StackOver.Hom M S := evaluationProductMorphism Y n 0
    let p : StackInGroupoids.Hom S.X (schemeStack Y.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S)
      (hev : IsProperMorphismDMStacks hM hS ev) (k : ℕ) (m : ℤ)
      (x : rationalChowGroup M.X m),
      chowProperPushforward ℂ (m - (k : ℤ)) hM hS ev hev
        (stableMapIndexChernCharacter n 0 ((normalChartEtaleModule Y.scheme).obj V.obj)
          (zariskiEtaleModule_isFiniteLocallyFree Y.scheme V) k m x) =
      (dmStackChernCharacter S hS).1 (stackFiniteLocallyFree_pullback p E) r
        (stackFiniteLocallyFree_pullback_rank p E r hr) k m
        (chowProperPushforward ℂ m hM hS ev hev x) := by
  intro M hM T S ev p hS hev k m x
  let E' := stackFiniteLocallyFree_pullback p E
  have hr' := stackFiniteLocallyFree_pullback_rank p E r hr
  have h := qrrFlowZero_evalCharacter Y n i V E r hr e k m
  obtain ⟨j⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
    (stackFiniteLocallyFree_pullbackCompIso ev.left p E)
  have he := dmStackChernCharacter_eq_of_toEtale_iso M hM _ _ r
    (stackFiniteLocallyFree_pullback_rank ev.left E' r hr')
    (stackFiniteLocallyFree_pullback_rank (ev.left.vcomp p) E r hr) j k m
  rw [h.trans he.symm, (dmStackChernCharacter_def M hM).1,
    (dmStackChernCharacter_def S hS).1]
  exact chernPolynomialOperation_properPushforward hM hS ev hev E' r hr' _ k m x

end HodgeAtoms.Stack

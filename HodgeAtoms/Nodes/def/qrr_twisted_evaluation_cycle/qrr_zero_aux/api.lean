module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- At `j = 0` the twisted evaluation cycle is the evaluation pushforward of the descendant
psi-capped virtual class, using the canonical stack-to-scheme Chow comparison. -/
theorem qrrTwistedEvaluationCycle_zero_eq_descendantPsiCapClass
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) :
    let D : ℤ := Stack.gwVirtualDimension F n β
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
    let hM := stableMapDMRealization_dm F n β
    let hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
    let hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
    let ev : StackOver.Hom M FnStack := evaluationProductMorphism F n β
    let hEvProper : IsProperMorphismDMStacks hM hFn ev :=
      properDMStack_hom_isProper hM hFn hMprop ev
    HEq (qrrTwistedEvaluationCycle F W hW V n β b 0)
      (LinearMap.lTensor ℚ
        (chowGroupSchemeStackHom ℂ Fn.left (D - ∑ i, (b i : ℤ))).toIntLinearMap
        (chowProperPushforward ℂ (D - ∑ i, (b i : ℤ)) hM hFn ev hEvProper
          (descendantPsiCapClass F n β b (D - ∑ i, (b i : ℤ))))) := by
  classical
  let M := stableMapDMRealization F n β
  let A : ℤ → Type _ := fun d => rationalChowGroup M.X d
  let Fn := schemePower F.over n
  let D : ℤ := Stack.gwVirtualDimension F n β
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
  let bsum : ℤ := ∑ i, (b i : ℤ)
  let m : ℤ := D - bsum
  let descOld : A m :=
    DirectSum.component ℚ ℤ A m
      (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
        (DirectSum.lof ℚ ℤ A D (virtualFundamentalClass F n β D)))
  let descPsi : A m := descendantPsiCapClass F n β b m

  have hLofCast : ∀ {a b : ℤ} (h : a = b) (x : A a),
      DirectSum.lof ℚ ℤ A b (cast (congrArg A h) x) = DirectSum.lof ℚ ℤ A a x := by
    intro a b h x
    cases h
    rfl
  have hCompLofCast : ∀ {a b : ℤ} (h : a = b) (x : A a),
      DirectSum.component ℚ ℤ A b (DirectSum.lof ℚ ℤ A a x) = cast (congrArg A h) x := by
    intro a b h x
    cases h
    simp

  have hMdm := (stableMapDMRealization_dm F n β).1
  have hMsep := (stableMapDMRealization_dm F n β).2.1
  have hMft := (stableMapDMRealization_dm F n β).2.2
  have hY := stableMapDMRealization_dm F n β
  let p : StableMapMarkedCotangentPresentation F n β hMdm :=
    chosenStableMapMarkedCotangentPresentation F n β hMdm
  let Lc := fun i : Fin n => stableMapPsiPowerCotangentModule F n β hMdm p i
  have hLcInv : ∀ i : Fin n, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) (Lc i) :=
    fun i => stableMapPsiPowerCotangentModule_isInvertible F n β hMdm p i

  let E : Fin n → Module.End ℚ (DirectSum ℤ A) :=
    fun i => stableMapPsiPowerTotal F n β i 1
  have hE (i : Fin n) (d : ℤ) (x : A d) :
      E i (DirectSum.lof ℚ ℤ A d x) =
        DirectSum.lof ℚ ℤ A (d - ((1 : ℕ) : ℤ))
          (stableMapPsiPower F n β i 1 d x) := by
    change stableMapPsiPowerTotal F n β i 1 (DirectSum.lof ℚ ℤ A d x) =
      DirectSum.lof ℚ ℤ A (d - ((1 : ℕ) : ℤ))
        (stableMapPsiPower F n β i 1 d x)
    unfold stableMapPsiPowerTotal
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply]
    rfl
  have hIter (i : Fin n) (e : ℕ) (d : ℤ) (x : A d) :
      (E i ^ e) (DirectSum.lof ℚ ℤ A d x) =
        DirectSum.lof ℚ ℤ A (d - (e : ℤ))
          (firstChernChowOperationIter M hY (Lc i) e d x) := by
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) (Lc i) := hLcInv i
    induction e generalizing d x with
    | zero =>
        rw [pow_zero, Module.End.one_apply,
          firstChernChowOperationIter_zero M hY (Lc i) d (by simp) x]
        exact (hLofCast (by simp : d = d - ((0 : ℕ) : ℤ)) x).symm
    | succ e ih =>
        rw [pow_succ', Module.End.mul_apply, ih d x]
        have hE1 :
            E i (DirectSum.lof ℚ ℤ A (d - (e : ℤ))
              (firstChernChowOperationIter M hY (Lc i) e d x)) =
            DirectSum.lof ℚ ℤ A ((d - (e : ℤ)) - ((1 : ℕ) : ℤ))
              (firstChernChowOperation M hY (Lc i) (d - (e : ℤ))
                (firstChernChowOperationIter M hY (Lc i) e d x)) := by
          rw [hE i (d - (e : ℤ))
            (firstChernChowOperationIter M hY (Lc i) e d x)]
          congr 1
          simpa [Lc, hY] using
            (firstChernChowOperation_stableMapPsiPowerCotangentModule F n β hMdm p i
              (d - (e : ℤ)) (firstChernChowOperationIter M hY (Lc i) e d x)).symm
        rw [hE1, firstChernChowOperationIter_succ M hY (Lc i) e d (by omega) x]
        exact (hLofCast (by omega :
          (d - (e : ℤ)) - ((1 : ℕ) : ℤ) = d - ((e + 1 : ℕ) : ℤ)) _).symm
  have hTotPow (i : Fin n) (e : ℕ) :
      stableMapPsiPowerTotal F n β i e = E i ^ e := by
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    change stableMapPsiPowerTotal F n β i e (DirectSum.lof ℚ ℤ A d x) =
      (E i ^ e) (DirectSum.lof ℚ ℤ A d x)
    rw [hIter i e d x]
    unfold stableMapPsiPowerTotal
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply]
    rw [stableMapPsiPower_eq.{0, 0} F n β hMdm i e d]

  have hExpand (l : List (Fin n)) :
      (l.map fun i => E i ^ (b i)).prod =
        ((l.flatMap fun i => List.replicate (b i) i).map E).prod := by
    induction l with
    | nil => simp
    | cons i t ih =>
        rw [List.map_cons, List.prod_cons, ih]
        rw [List.flatMap_cons, List.map_append, List.prod_append]
        congr 1
        rw [List.map_replicate, List.prod_replicate]

  have hProd : ∀ (l : List (Fin n)),
      ∀ (d : ℤ) (u : ∀ q, A q),
        (l.map E).prod
            (DirectSum.lof ℚ ℤ A (d + (l.length : ℤ)) (u (d + (l.length : ℤ)))) =
          DirectSum.lof ℚ ℤ A d
            ((l.foldr (fun i y => stableMapPsiPowerStep F n β i y) u) d) := by
    intro l
    induction l with
    | nil =>
        intro d u
        change DirectSum.lof ℚ ℤ A (d + ((0 : ℕ) : ℤ)) (u (d + ((0 : ℕ) : ℤ))) =
          DirectSum.lof ℚ ℤ A d (u d)
        rw [show d + ((0 : ℕ) : ℤ) = d by simp]
    | cons i t ih =>
        intro d u
        have hidx : d + (((i :: t).length : ℕ) : ℤ) = (d + 1) + (t.length : ℤ) := by
          simp [Nat.cast_add, Nat.cast_one]
          omega
        rw [hidx, List.map_cons, List.prod_cons, Module.End.mul_apply]
        rw [ih (d + 1) u]
        rw [hE i (d + 1)
          ((t.foldr (fun i y => stableMapPsiPowerStep F n β i y) u) (d + 1))]
        rw [List.foldr_cons, stableMapPsiPowerStep_apply]
        exact (hLofCast
          (show (d + 1) - ((1 : ℕ) : ℤ) = d by omega) _).symm

  have hStepComm (i j : Fin n) (u : ∀ q, A q) :
      stableMapPsiPowerStep F n β i (stableMapPsiPowerStep F n β j u) =
        stableMapPsiPowerStep F n β j (stableMapPsiPowerStep F n β i u) :=
    stableMapPsiPowerStep_comm F n β i j u
  have hFoldrStep : ∀ (a : Fin n) (l : List (Fin n)) (w : ∀ q, A q),
      List.foldr (fun i y => stableMapPsiPowerStep F n β i y)
          (stableMapPsiPowerStep F n β a w) l =
        stableMapPsiPowerStep F n β a
          (List.foldr (fun i y => stableMapPsiPowerStep F n β i y) w l) := by
    intro a l
    induction l with
    | nil => intro w; rfl
    | cons b t ih =>
        intro w
        rw [List.foldr_cons, List.foldr_cons, ih w]
        rw [hStepComm b a]
  have hFoldlEq : ∀ (l : List (Fin n)) (w : ∀ q, A q),
      List.foldl (fun a i => stableMapPsiPowerStep F n β i a) w l =
        List.foldr (fun i y => stableMapPsiPowerStep F n β i y) w l := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih =>
        intro w
        rw [List.foldl_cons, List.foldr_cons, ih (stableMapPsiPowerStep F n β a w)]
        rw [hFoldrStep a t w]

  let L := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  have hLenNat : L.length = ∑ i : Fin n, b i := by
    simp only [L, List.length_flatMap, List.length_replicate]
    exact (Fin.sum_univ_def b).symm
  have hLenInt : (L.length : ℤ) = bsum := by
    dsimp only [bsum]
    exact_mod_cast hLenNat
  let v : ∀ q, A q := fun q => virtualFundamentalClass F n β q
  have hProdeq :
      ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod =
        (L.map E).prod := by
    simp_rw [hTotPow]
    exact hExpand (List.finRange n)
  have hRun := hProd L m v
  have hidx : m + (L.length : ℤ) = D := by
    rw [hLenInt]
    dsimp only [m]
    omega
  rw [hidx] at hRun
  have hDesc : descOld = descPsi := by
    dsimp only [descOld, descPsi]
    rw [descendantPsiCapClass_eq_fold F n β b m]
    rw [hFoldlEq L v]
    rw [hProdeq]
    rw [hRun, DirectSum.component.lof_self]

  have hTwist (d : ℤ) (x : A d) :
      qrrTwistingOperation n β W hW V 0 d x =
        rationalChowReindex (X := M.X)
          (show d = d - ((0 : ℕ) : ℤ) by simp) x := by
    unfold qrrTwistingOperation
    rw [qrrTwistingOperationTotal_zero (Y := F)]
    simp only [LinearMap.comp_apply, Module.End.one_apply]
    rw [hCompLofCast (show d = d - ((0 : ℕ) : ℤ) by simp) x]
    rw [rationalChowReindex_apply]

  have hLensReindex : ∀ {a b : ℤ} (h : a = b) (x : A a),
      HEq
        (LinearMap.lTensor ℚ
          (chowGroupSchemeStackHom ℂ Fn.left b).toIntLinearMap
          (chowProperPushforward ℂ b hM hFn ev hEvProper
            (rationalChowReindex (X := M.X) h x)))
        (LinearMap.lTensor ℚ
          (chowGroupSchemeStackHom ℂ Fn.left a).toIntLinearMap
          (chowProperPushforward ℂ a hM hFn ev hEvProper x)) := by
    intro a b h x
    subst h
    apply heq_of_eq
    simp only [rationalChowReindex_rfl]

  unfold qrrTwistedEvaluationCycle
  dsimp only
  change HEq
    (LinearMap.lTensor ℚ
      (chowGroupSchemeStackHom ℂ Fn.left (m - ((0 : ℕ) : ℤ))).toIntLinearMap
      (chowProperPushforward ℂ (m - ((0 : ℕ) : ℤ)) hM hFn ev hEvProper
        (qrrTwistingOperation n β W hW V 0 m descOld)))
    (LinearMap.lTensor ℚ
      (chowGroupSchemeStackHom ℂ Fn.left m).toIntLinearMap
      (chowProperPushforward ℂ m hM hFn ev hEvProper descPsi))
  rw [hTwist m descOld]
  rw [hDesc]
  exact hLensReindex (show m = m - ((0 : ℕ) : ℤ) by simp) descPsi

end HodgeAtoms

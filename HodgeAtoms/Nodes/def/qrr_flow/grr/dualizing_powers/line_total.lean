module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalization_evaluation
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_pullback_aux

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

variable {X : StackOver B₀} (hX : IsSeparatedDMFiniteType X)

/-- The first Chern class of a line bundle depends only on its isomorphism class. -/
theorem qrrFlowGRRLineTotal_congr (L N : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L)
    (hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N)
    (e : L ≅ N) : qrrFlowGRRLineTotal hX L hL = qrrFlowGRRLineTotal hX N hN := by
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
  change qrrFlowGRRLineTotal hX L hL (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ) =
    qrrFlowGRRLineTotal hX N hN (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ)
  rw [qrrFlowGRRLineTotal_lof, qrrFlowGRRLineTotal_lof, firstChernChowOperation_iso X hX L N e m]

/-- The first Chern classes of two line bundles commute. -/
theorem qrrFlowGRRLineTotal_commute
    (L N : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L)
    (hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N)
    (z : CH[X]) :
    qrrFlowGRRLineTotal hX L hL (qrrFlowGRRLineTotal hX N hN z) =
      qrrFlowGRRLineTotal hX N hN (qrrFlowGRRLineTotal hX L hL z) := by
  have h : qrrFlowGRRLineTotal hX L hL ∘ₗ qrrFlowGRRLineTotal hX N hN =
      qrrFlowGRRLineTotal hX N hN ∘ₗ qrrFlowGRRLineTotal hX L hL := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    change qrrFlowGRRLineTotal hX L hL (qrrFlowGRRLineTotal hX N hN
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ)) =
      qrrFlowGRRLineTotal hX N hN (qrrFlowGRRLineTotal hX L hL
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ))
    rw [qrrFlowGRRLineTotal_lof, qrrFlowGRRLineTotal_lof, qrrFlowGRRLineTotal_lof,
      qrrFlowGRRLineTotal_lof]
    exact congrArg _ (firstChernChowOperation_commutativity (K := ℂ) X hX L N m γ)
  exact LinearMap.congr_fun h z

/-- The first Chern class of a tensor product of two line bundles is the sum of the first Chern
classes. -/
theorem qrrFlowGRRLineTotal_tensor
    (A B T : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    (hA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj A))
    (hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj B))
    (hT : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj T))
    (e : T ≅ TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing X.X.toSchPseudofunctor) A B) :
    qrrFlowGRRLineTotal hX _ hT = qrrFlowGRRLineTotal hX _ hA + qrrFlowGRRLineTotal hX _ hB := by
  let R := structureSheafCommRing X.X.toSchPseudofunctor
  let from' := SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv
  let to' := SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).hom
  let a : to'.obj (from'.obj A) ≅ A :=
    restrictScalarsIso_of_inv (structureSheafComparison X.X) (Iso.refl _)
  let b : to'.obj (from'.obj B) ≅ B :=
    restrictScalarsIso_of_inv (structureSheafComparison X.X) (Iso.refl _)
  let u : TauCeti.SheafOfModules.tensorProduct R (to'.obj (from'.obj A)) (to'.obj (from'.obj B)) ≅
      TauCeti.SheafOfModules.tensorProduct R A B :=
    TauCeti.SheafOfModules.tensorProductCongrLeft R a ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight R b
  have v : from'.obj T ≅ from'.obj (TauCeti.SheafOfModules.tensorProduct R (to'.obj (from'.obj A))
      (to'.obj (from'.obj B))) := from'.mapIso (e ≪≫ u.symm)
  have hAB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (from'.obj (TauCeti.SheafOfModules.tensorProduct R (to'.obj (from'.obj A))
        (to'.obj (from'.obj B)))) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1}
      (R := structureSheaf X.X.toSchPseudofunctor) v
  rw [qrrFlowGRRLineTotal_congr hX _ _ hT hAB v]
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
  change qrrFlowGRRLineTotal hX _ hAB (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ) =
    qrrFlowGRRLineTotal hX _ hA (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ) +
      qrrFlowGRRLineTotal hX _ hB (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ)
  rw [qrrFlowGRRLineTotal_lof, qrrFlowGRRLineTotal_lof, qrrFlowGRRLineTotal_lof, ← map_add]
  exact congrArg _ (LinearMap.congr_fun
    (firstChernChowOperation_tensor_additivity (K := ℂ) X hX (from'.obj A) (from'.obj B) m) γ)

/-- The powers of the first Chern class on a class of one degree. -/
theorem qrrFlowGRRLineTotal_pow_lof (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L)
    (e : ℕ) (m : ℤ) (γ : rationalChowGroup X.X m) :
    (qrrFlowGRRLineTotal hX L hL ^ e) (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (e : ℤ))
        (@firstChernChowOperationIter ℂ _ X hX L hL e m γ) := by
  induction e with
  | zero =>
    rw [firstChernChowOperationIter_zero X hX L m (by simp) γ, ← rationalChowReindex_apply]
    exact (directSum_of_rationalChowReindex (show m = m - ((0 : ℕ) : ℤ) by simp) γ).symm
  | succ e ih =>
    rw [pow_succ']
    refine (congrArg (qrrFlowGRRLineTotal hX L hL) ih).trans ?_
    rw [qrrFlowGRRLineTotal_lof, firstChernChowOperationIter_succ X hX L e m (by push_cast; ring) γ,
      ← rationalChowReindex_apply]
    exact (directSum_of_rationalChowReindex
      (show m - (e : ℤ) - 1 = m - ((e + 1 : ℕ) : ℤ) by push_cast; ring) _).symm

/-- The first Chern class of the divisor of a section `s` of a flat map `q` of relative dimension
one takes a class pulled back along `q` to its pushforward along `s`. -/
theorem qrrFlowGRRLineTotal_section {Y : StackOver B₀} (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1) (s : StackOver.Hom Y X)
    (Gamma : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (s.left.vcomp q.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (D : StackEffectiveCartierDivisor X.X hX.1)
    (hD : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
      (locallyFreeSectionZeroSubstack hX.1
          (StackEffectiveCartierDivisor.lineBundle hX.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : (StackOver.toOver Y).left.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj
        (StackEffectiveCartierDivisor.lineBundle hX.1 D)))
    (hsp : IsProperMorphismDMStacks hY hX s) (z : CH[Y]) :
    qrrFlowGRRLineTotal hX _ hN (qrrFlowGRRPull hX hY q hq 1 hpure z) =
      qrrFlowGRRPush hY hX s hsp z := by
  have h : qrrFlowGRRLineTotal hX _ hN ∘ₗ qrrFlowGRRPull hX hY q hq 1 hpure =
      qrrFlowGRRPush hY hX s hsp := by
    refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun γ => ?_
    change qrrFlowGRRLineTotal hX _ hN (qrrFlowGRRPull hX hY q hq 1 hpure
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) k γ)) =
      qrrFlowGRRPush hY hX s hsp (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) k γ)
    rw [qrrFlowGRRPull_lof, qrrFlowGRRLineTotal_lof, qrrFlowGRRPush_lof]
    have hF := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
    have hab : (@firstChernChowOperation ℂ _ X hX _ hN (k + ((1 : ℕ) : ℤ))).comp
          (rationalChowFlatPullback hX hY q hq 1 hpure k) =
        (rationalChowReindex (X := X.X) (by omega : k = k + ((1 : ℕ) : ℤ) - 1)).comp
          (chowProperPushforward ℂ k hY hX s hsp) := by
      apply rationalChowGroup_linearMap_ext hY k
      rintro ⟨W, hw⟩
      rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY W k hw]
      exact sectionCaseDivisor_of_chart_evaluation hX hY q hq hpure s Gamma hs D hD
        (section_case_normalization_evaluation X hX _
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)) W k hw.1 hw.2
    exact (congrArg _ (LinearMap.congr_fun hab γ)).trans
      (directSum_of_rationalChowReindex (show k = k + ((1 : ℕ) : ℤ) - 1 by omega) _)
  exact LinearMap.congr_fun h z

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_curve_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.pushforward_flat_pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Bicategory
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

private lemma chowGroupSchemeStackHom_flatPullback_of_eq
    {U V : Scheme.{0}}
    [U.Over (Spec (.of ℂ))] [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (U ↘ Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (p : U ⟶ V) [p.IsOver (Spec (.of ℂ))] [Flat p] (r : ℕ) [PureRelativeDimension r p] (k : ℤ)
    {sU : StackInGroupoids.Hom (schemeStack U) (schemeStack (Spec (.of ℂ)))}
    {sV : StackInGroupoids.Hom (schemeStack V) (schemeStack (Spec (.of ℂ)))}
    (hsU : sU = ofPresheafHom (yoneda.map (U ↘ Spec (.of ℂ))))
    (hsV : sV = ofPresheafHom (yoneda.map (V ↘ Spec (.of ℂ))))
    (hX : IsDeligneMumford (⟨schemeStack U, sU⟩ : StackOver (Spec (.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (⟨schemeStack U, sU⟩ : StackOver (Spec (.of ℂ))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (⟨schemeStack U, sU⟩ : StackOver (Spec (.of ℂ))))
    (hY : IsDeligneMumford (⟨schemeStack V, sV⟩ : StackOver (Spec (.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (⟨schemeStack V, sV⟩ : StackOver (Spec (.of ℂ))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (⟨schemeStack V, sV⟩ : StackOver (Spec (.of ℂ))))
    (g : StackOver.Hom (⟨schemeStack U, sU⟩ : StackOver (Spec (.of ℂ)))
      (⟨schemeStack V, sV⟩ : StackOver (Spec (.of ℂ))))
    (hgl : g.left = ofPresheafHom (yoneda.map p))
    (hg : IsFlatMorphismDMStacks g.left) (hr : IsPureRelativeDimensionDMStacks g.left r)
    (x : rationalChowGroup (schemeStack V) k) :
    LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ U (k + (r : ℤ))).toIntLinearMap
        (rationalChowFlatPullback hX hY g hg r hr k x) =
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ p r (n := k)).toIntLinearMap
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ V k).toIntLinearMap x) := by
  subst hsU
  subst hsV
  exact chowGroupSchemeStackHom_flatPullback ℂ p r k hX hY g hgl hg hr x

private lemma evalCycle_clause2_drop
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) (T C : Over (Spec (.of ℂ)))
    (π : C ⟶ T) (e : T ⟶ schemePower Y.over n) (φ : C ⟶ schemePower Y.over (n + 1)) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1
    let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
    let hT : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let hYn1 : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over (n + 1)).left,
        schemeStackMap (schemePower Y.over (n + 1)).hom⟩
    ∀ (f : StackOver.Hom hT M) (πS : StackOver.Hom hC hT)
      (L : StackOver.Hom hC M') (φS : StackOver.Hom hC hYn1)
      (_θ : @Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := hC.X.toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
        (Pseudofunctor.StrongTrans.vcomp L.left g.left)),
      πS.left = schemeStackMap π.left →
      φS.left = schemeStackMap φ.left →
      f.left.vcomp (evaluationProductMorphism Y n β).left = schemeStackMap e.left →
      L.left.vcomp (evaluationProductMorphism Y (n + 1) β).left = φS.left →
      φ ≫ schemePowerDropFirst Y.over n = π ≫ e := by
  intro M M' g hC hT hYn1 f πS L φS θ hπ hφ heLeft hev
  obtain ⟨drop, hdrop, hstabEv⟩ := firstMarkingStabilization_evaluationProduct Y n β (Or.inl hβ)
  let ev := (evaluationProductMorphism Y n β).left
  let ev' := (evaluationProductMorphism Y (n + 1) β).left
  have hstabEvL : g.left.vcomp ev = ev'.vcomp drop.left := congrArg Over.Hom.left hstabEv
  let i12 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := hC.X.toSchPseudofunctor)
        (G := (schemeStack (schemePower Y.over n).left).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp πS.left (Pseudofunctor.StrongTrans.vcomp f.left ev))
      (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp πS.left f.left) ev) :=
    (Pseudofunctor.StrongTrans.associator πS.left f.left ev).symm
  let i23 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := hC.X.toSchPseudofunctor)
        (G := (schemeStack (schemePower Y.over n).left).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp πS.left f.left) ev)
      (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp L.left g.left) ev) :=
    { hom := Pseudofunctor.StrongTrans.whiskerRight θ.hom ev
      inv := Pseudofunctor.StrongTrans.whiskerRight θ.inv ev
      hom_inv_id := by
        ext V X
        show (ev.app V).toFunctor.map ((θ.hom.as.app V).toNatTrans.app X) ≫
          (ev.app V).toFunctor.map ((θ.inv.as.app V).toNatTrans.app X) = 𝟙 _
        have h1 : (θ.hom.as.app V).toNatTrans.app X ≫ (θ.inv.as.app V).toNatTrans.app X = 𝟙 _ :=
          congrArg (fun γ => (γ.as.app V).toNatTrans.app X) θ.hom_inv_id
        exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg (ev.app V).toFunctor.map h1).trans (CategoryTheory.Functor.map_id _ _))
      inv_hom_id := by
        ext V X
        show (ev.app V).toFunctor.map ((θ.inv.as.app V).toNatTrans.app X) ≫
          (ev.app V).toFunctor.map ((θ.hom.as.app V).toNatTrans.app X) = 𝟙 _
        have h1 : (θ.inv.as.app V).toNatTrans.app X ≫ (θ.hom.as.app V).toNatTrans.app X = 𝟙 _ :=
          congrArg (fun γ => (γ.as.app V).toNatTrans.app X) θ.inv_hom_id
        exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg (ev.app V).toFunctor.map h1).trans (CategoryTheory.Functor.map_id _ _)) }
  let i34 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := hC.X.toSchPseudofunctor)
        (G := (schemeStack (schemePower Y.over n).left).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp L.left g.left) ev)
      (Pseudofunctor.StrongTrans.vcomp L.left (Pseudofunctor.StrongTrans.vcomp g.left ev)) :=
    Pseudofunctor.StrongTrans.associator L.left g.left ev
  let i45 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := hC.X.toSchPseudofunctor)
        (G := (schemeStack (schemePower Y.over n).left).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp L.left (Pseudofunctor.StrongTrans.vcomp g.left ev))
      (Pseudofunctor.StrongTrans.vcomp L.left (Pseudofunctor.StrongTrans.vcomp ev' drop.left)) :=
    eqToIso (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp L.left k) hstabEvL)
  let i56 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := hC.X.toSchPseudofunctor)
        (G := (schemeStack (schemePower Y.over n).left).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp L.left (Pseudofunctor.StrongTrans.vcomp ev' drop.left))
      (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp L.left ev') drop.left) :=
    (Pseudofunctor.StrongTrans.associator L.left ev' drop.left).symm
  have heq : Pseudofunctor.StrongTrans.vcomp πS.left (Pseudofunctor.StrongTrans.vcomp f.left ev) =
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp L.left ev') drop.left :=
    HodgeAtoms.hom_schemeStack_eq_of_iso (i12 ≪≫ i23 ≪≫ i34 ≪≫ i45 ≪≫ i56)
  have hsm : schemeStackMap (φ.left ≫ (schemePowerDropFirst Y.over n).left) =
      schemeStackMap (π.left ≫ e.left) := by
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, ← hφ, ← hev, ← hdrop, ← hπ, ← heLeft]
    exact heq.symm
  obtain ⟨k0, _, hkUniq⟩ :=
    schemeStackHom_representation (schemeStackMap (π.left ≫ e.left))
  have hleft : φ.left ≫ (schemePowerDropFirst Y.over n).left = π.left ≫ e.left :=
    (hkUniq _ hsm.symm).trans (hkUniq _ rfl).symm
  exact Over.OverMorphism.ext hleft

private lemma evalCycle_clause3
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ) (T : Over (Spec (.of ℂ))) [IsLocallyNoetherian T.left] [IsProper T.hom] :
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    let M := stableMapDMRealization Y n β
    let hT := schemeStackOver_dm_ft T
    let Yn := schemePower Y.over n
    let hYn := schemePower_projective_integral Y n
    letI : AlgebraicGeometry.IsIntegral Yn.left := hYn.1
    letI : IsLocallyNoetherian Yn.left := hYn.2.1
    letI : IsProjective Yn.hom := hYn.2.2.1
    letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
    letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Yn.hom)
    ∀ (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M)
      (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩ M)
      (hfProper : IsProperMorphismDMStacks hT hM f)
      (e : T ⟶ Yn),
      letI : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
      letI : IsProper e.left := by
        have : IsProper (e.left ≫ Yn.hom) := by rw [Over.w e]; exact inferInstance
        exact IsProper.of_comp e.left Yn.hom
      f.left.vcomp (evaluationProductMorphism Y n β).left = schemeStackMap e.left →
      ∀ (t : rationalChowGroup (schemeStack T.left) (d : ℤ)),
        evaluationCycleClass Y n β d (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t) =
          projectiveCycleClass Yn (d : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap
              (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap t)) := by
  let _ : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  let _ : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  intro M hT Yn hYn
  let _ : AlgebraicGeometry.IsIntegral Yn.left := hYn.1
  let _ : IsLocallyNoetherian Yn.left := hYn.2.1
  let _ : IsProjective Yn.hom := hYn.2.2.1
  let _ : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  let _ : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Yn.hom)
  intro hM f hfProper e
  let _ : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
  let _ : IsProper e.left := by
    have : IsProper (e.left ≫ Yn.hom) := by rw [Over.w e]; exact inferInstance
    exact IsProper.of_comp e.left Yn.hom
  intro heLeft t
  dsimp only [evaluationCycleClass]
  congr 1
  let hTStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
  let hYnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let hYnDM := schemeStackOver_dm_ft Yn
  let fe : StackOver.Hom hTStack hYnStack := Over.homMk (schemeStackMap e.left) (by
    change (schemeStackMap e.left).vcomp (schemeStackMap Yn.hom) = schemeStackMap T.hom
    rw [← schemeStackMap_comp_eq, Over.w e])
  have hComp : CategoryStruct.comp (X := hTStack.toOver) (Y := M.toOver) (Z := hYnStack.toOver)
      f (evaluationProductMorphism Y n β) = fe :=
    Over.OverMorphism.ext heLeft
  have hfeProper : IsProperMorphismDMStacks hT hYnDM fe :=
    properDMStack_hom_isProper hT hYnDM (schemeStackOver_isProper T) fe
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM' : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M := ⟨hMdm, hMsep, hMft⟩
  have hEvProper : IsProperMorphismDMStacks hM' hYnDM (evaluationProductMorphism Y n β) :=
    properDMStack_hom_isProper hM' hYnDM hMprop (evaluationProductMorphism Y n β)
  have hPush :
      chowProperPushforward ℂ (d : ℤ) hM' hYnDM (evaluationProductMorphism Y n β) hEvProper
          (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t) =
        chowProperPushforward ℂ (d : ℤ) hT hYnDM fe hfeProper t :=
    (chowProperPushforward_of_comp_eq hT hM hYnDM (d : ℤ) f (evaluationProductMorphism Y n β) fe
      hComp hfProper hEvProper hfeProper t).symm
  rw [hPush]
  exact chowGroupSchemeStackHom_properPushforward ℂ T Yn e (d : ℤ) hT hYnDM fe rfl hfeProper t

private lemma evalCycle_clause4
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) (d : ℕ) (T C : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian T.left] [IsProper T.hom]
    (π : C ⟶ T) [PrestableFamily π.left] :
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1
    let hT := schemeStackOver_dm_ft T
    let Yn1 := schemePower Y.over (n + 1)
    let hYn1 := schemePower_projective_integral Y (n + 1)
    letI : AlgebraicGeometry.IsIntegral Yn1.left := hYn1.1
    letI : IsLocallyNoetherian Yn1.left := hYn1.2.1
    letI : IsProjective Yn1.hom := hYn1.2.2.1
    letI : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
    letI : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Yn1.hom)
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) := by
      have h : C.hom = π.left ≫ T.hom := (Over.w π).symm
      rw [show (C.left ↘ Spec (.of ℂ)) = C.hom from rfl, h]
      exact inferInstance
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨Over.w π⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : AlgebraicGeometry.Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    ∀ (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M)
      (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M')
      (flat : IsFlatMorphismDMStacks g.left)
      (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩ M)
      (hfProper : IsProperMorphismDMStacks hT hM f)
      (φ : C ⟶ Yn1),
      letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
      letI : IsProper φ.left := by
        have hCprop : IsProper C.hom := by
          rw [(Over.w π).symm]; exact inferInstance
        have : IsProper (φ.left ≫ Yn1.hom) := by rw [Over.w φ]; exact hCprop
        exact IsProper.of_comp φ.left Yn1.hom
      let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
      let hTStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
      let hYn1Stack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
      ∀ (πS : StackOver.Hom hC hTStack) (L : StackOver.Hom hC M') (φS : StackOver.Hom hC hYn1Stack)
        (θ : @Iso _
          (Pseudofunctor.StrongTrans.homCategory (F := hC.X.toSchPseudofunctor)
            (G := M.X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
          (Pseudofunctor.StrongTrans.vcomp L.left g.left)),
        πS.left = schemeStackMap π.left →
        φS.left = schemeStackMap φ.left →
        L.left.vcomp (evaluationProductMorphism Y (n + 1) β).left = φS.left →
        (StackOver.twoFibreProductLiftWithCells f g πS L θ).1.left.IsFiberwiseEquiv →
        ∀ (t : rationalChowGroup (schemeStack T.left) (d : ℤ)),
          evaluationCycleClass Y (n + 1) β (d + 1)
              (rationalChowFlatPullback hM' hM g flat 1 pure (d : ℤ)
                (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t)) =
            projectiveCycleClass Yn1 ((d + 1 : ℕ) : ℤ)
              (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
                (LinearMap.lTensor ℚ
                  (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
                  (LinearMap.lTensor ℚ
                    (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap t))) := by
  let _ : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  let _ : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  intro M M' g hT Yn1 hYn1
  let _ : AlgebraicGeometry.IsIntegral Yn1.left := hYn1.1
  let _ : IsLocallyNoetherian Yn1.left := hYn1.2.1
  let _ : IsProjective Yn1.hom := hYn1.2.2.1
  let _ : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
  let _ : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Yn1.hom)
  let _ : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  let _ : IsProper π.left := inferInstance
  let _ : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) := by
    have h : C.hom = π.left ≫ T.hom := (Over.w π).symm
    rw [show (C.left ↘ Spec (.of ℂ)) = C.hom from rfl, h]
    exact inferInstance
  let _ : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
  let _ : π.left.IsOver (Spec (.of ℂ)) := ⟨Over.w π⟩
  let _ : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
  let _ : AlgebraicGeometry.Flat π.left := inferInstance
  let _ : PureRelativeDimension 1 π.left := inferInstance
  have hCprop : IsProper C.hom := by
    rw [(Over.w π).symm]; exact inferInstance
  have : IsProper C.hom := hCprop
  intro hM hM' flat pure f hfProper φ
  let _ : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
  let _ : IsProper φ.left := by
    have : IsProper (φ.left ≫ Yn1.hom) := by rw [Over.w φ]; exact hCprop
    exact IsProper.of_comp φ.left Yn1.hom
  intro hC hTStack hYn1Stack πS L φS θ hπ hφ hev hE t
  dsimp only [evaluationCycleClass]
  congr 1
  have hCDM := schemeStackOver_dm_ft C
  have hYn1DM := schemeStackOver_dm_ft Yn1
  have hπFlat : IsFlatMorphismDMStacks πS.left := by
    rw [hπ]; exact schemeStackMap_isFlatMorphismDMStacks
  have hπPure : IsPureRelativeDimensionDMStacks πS.left 1 := by
    rw [hπ]; exact schemeStackMap_isPureRelativeDimensionDMStacks
  have hLProper : IsProperMorphismDMStacks hCDM hM' L :=
    properDMStack_hom_isProper hCDM hM' (schemeStackOver_isProper C) L
  have hφProper : IsProperMorphismDMStacks hCDM hYn1DM φS :=
    properDMStack_hom_isProper hCDM hYn1DM (schemeStackOver_isProper C) φS
  obtain ⟨_, _, hM'ft, hM'dm, hM'sep, hM'prop⟩ :=
    stableMapDMRealization_properties.{0} Y (n + 1) β
  have hM'2 : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M' := ⟨hM'dm, hM'sep, hM'ft⟩
  have hEv'Proper : IsProperMorphismDMStacks hM'2 hYn1DM (evaluationProductMorphism Y (n + 1) β) :=
    properDMStack_hom_isProper hM'2 hYn1DM hM'prop (evaluationProductMorphism Y (n + 1) β)
  have hevOver : CategoryStruct.comp (X := hC.toOver) (Y := M'.toOver) (Z := hYn1Stack.toOver)
      L (evaluationProductMorphism Y (n + 1) β) = φS :=
    Over.OverMorphism.ext hev
  have hSq := pushforward_flatPullback_of_square hM hM' hT hCDM hYn1DM
    f hfProper g flat 1 pure πS hπFlat hπPure L hLProper θ hE
    (evaluationProductMorphism Y (n + 1) β) hEv'Proper φS hφProper hevOver (d : ℤ) t
  change LinearMap.lTensor ℚ
        (chowGroupSchemeStackHom ℂ Yn1.left ((d : ℤ) + (1 : ℕ))).toIntLinearMap
        (chowProperPushforward ℂ ((d : ℤ) + (1 : ℕ)) hM'2 hYn1DM
          (evaluationProductMorphism Y (n + 1) β) hEv'Proper
          (rationalChowFlatPullback hM' hM g flat 1 pure (d : ℤ)
            (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t))) =
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 (n := (d : ℤ))).toIntLinearMap
          (LinearMap.lTensor ℚ
            (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap t))
  rw [hSq]
  rw [chowGroupSchemeStackHom_properPushforward ℂ C Yn1 φ ((d : ℤ) + (1 : ℕ)) hCDM hYn1DM
    φS hφ hφProper (rationalChowFlatPullback hCDM hT πS hπFlat 1 hπPure (d : ℤ) t)]
  have hπDef : πS.left = ofPresheafHom (yoneda.map π.left) :=
    hπ.trans (schemeStackMap_def π.left)
  have hFlat := chowGroupSchemeStackHom_flatPullback_of_eq π.left 1 (d : ℤ)
    (schemeStackMap_def C.hom) (schemeStackMap_def T.hom)
    hCDM hT πS hπDef hπFlat hπPure t
  rw [hFlat]

/-- Pulling back the first-marking stabilization morphism along a morphism `f : h_T ⟶ M_{0,n}(Y, β)`
from a proper `ℂ`-scheme `T` identifies the evaluation classes of `f_* t` and `g^* (f_* t)` with
the projective cycle classes of the scheme pushforwards of `t` and its flat pullback `π^* t` along
the induced prestable curve family `π : C ⟶ T`. -/
@[blueprint "stabilization_pullback_evaluation_cycle"]
theorem stabilizationPullback_evaluationCycle
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1
    ∀ (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M)
      (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M')
      (flat : IsFlatMorphismDMStacks g.left)
      (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (d : ℕ) (T : Over (Spec (.of ℂ)))
      [IsLocallyNoetherian T.left] [IsProper T.hom]
      (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩ M)
      (t : rationalChowGroup (schemeStack T.left) (d : ℤ)),
      letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
      letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType T.hom)
      let hT := schemeStackOver_dm_ft T
      let hfProper := properDMStack_hom_isProper hT hM (schemeStackOver_isProper T) f
      let tSch : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (d : ℤ)) :=
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap t
      let Yn := schemePower Y.over n
      let Yn1 := schemePower Y.over (n + 1)
      let hYn := schemePower_projective_integral Y n
      let hYn1 := schemePower_projective_integral Y (n + 1)
      letI : AlgebraicGeometry.IsIntegral Yn.left := hYn.1
      letI : IsLocallyNoetherian Yn.left := hYn.2.1
      letI : IsProjective Yn.hom := hYn.2.2.1
      letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
      letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Yn.hom)
      letI : AlgebraicGeometry.IsIntegral Yn1.left := hYn1.1
      letI : IsLocallyNoetherian Yn1.left := hYn1.2.1
      letI : IsProjective Yn1.hom := hYn1.2.2.1
      letI : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
      letI : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Yn1.hom)
      ∃ (ξ : GenusZeroStableMap Y.over n β T)
        (e : T ⟶ Yn)
        (φ : Over.mk (ξ.toStableMap.obj.of.obj.curve.toBase ≫ T.hom) ⟶ Yn1),
        let C : Over (Spec (.of ℂ)) := Over.mk (ξ.toStableMap.obj.of.obj.curve.toBase ≫ T.hom)
        let π : C ⟶ T := Over.homMk ξ.toStableMap.obj.of.obj.curve.toBase rfl
        let F : C ⟶ Y.over := Over.homMk
          (ξ.toStableMap.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) (by
            change (ξ.toStableMap.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) ≫
                Y.structureMap = ξ.toStableMap.obj.of.obj.curve.toBase ≫ T.hom
            rw [Category.assoc, pullback.condition, ← Category.assoc]
            exact congrArg (· ≫ T.hom) ξ.toStableMap.obj.of.obj.w)
        let pr0 : Yn1 ⟶ Y.over := Over.homMk
          (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0)
          (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) 0)
        letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
        letI : PrestableFamily π.left := ξ.toStableMap.obj.of.obj.curve.prestableFamily
        letI : IsProper π.left := inferInstance
        letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
          inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
        letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
        letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
        letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
        letI : AlgebraicGeometry.Flat π.left := inferInstance
        letI : PureRelativeDimension 1 π.left := inferInstance
        letI : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
        letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
        letI : IsProper e.left := by
          have : IsProper (e.left ≫ Yn.hom) := by rw [Over.w e]; exact inferInstance
          exact IsProper.of_comp e.left Yn.hom
        letI : IsProper φ.left := by
          have : IsProper (φ.left ≫ Yn1.hom) := by
            rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
          exact IsProper.of_comp φ.left Yn1.hom
        φ ≫ pr0 = F ∧
        φ ≫ schemePowerDropFirst Y.over n = π ≫ e ∧
        evaluationCycleClass Y n β d (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t) =
          projectiveCycleClass Yn (d : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap tSch) ∧
        evaluationCycleClass Y (n + 1) β (d + 1)
            (rationalChowFlatPullback hM' hM g flat 1 pure (d : ℤ)
              (chowProperPushforward ℂ (d : ℤ) hT hM f hfProper t)) =
          projectiveCycleClass Yn1 ((d + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tSch)) := by
  intro M M' g hM hM' flat pure d T _ _ f t
  obtain ⟨ξ, φ, πS, L, φS, θ, hπ, hφ, h0, hev, hE⟩ :=
    stabilizationPullback_curveSquare Y n β hβ T f
  let Yn := schemePower Y.over n
  let hTStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
  let hYnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let feL := f.left.vcomp (evaluationProductMorphism Y n β).left
  obtain ⟨eLeft, heLeft, _⟩ := schemeStackHom_representation feL
  have heW : eLeft ≫ Yn.hom = T.hom := by
    obtain ⟨_, _, hgUniq⟩ := schemeStackHom_representation (schemeStackMap T.hom)
    have h1 : schemeStackMap (eLeft ≫ Yn.hom) = schemeStackMap T.hom := by
      rw [schemeStackMap_comp_eq, ← heLeft]
      exact Over.w (CategoryStruct.comp (X := hTStack.toOver) (Y := M.toOver)
        (Z := hYnStack.toOver) f (evaluationProductMorphism Y n β))
    exact (hgUniq (eLeft ≫ Yn.hom) h1.symm).trans (hgUniq T.hom rfl).symm
  let e : T ⟶ Yn := Over.homMk eLeft heW
  let C : Over (Spec (.of ℂ)) := Over.mk (ξ.toStableMap.obj.of.obj.curve.toBase ≫ T.hom)
  let π : C ⟶ T := Over.homMk ξ.toStableMap.obj.of.obj.curve.toBase rfl
  let _ : PrestableFamily π.left := ξ.toStableMap.obj.of.obj.curve.prestableFamily
  refine ⟨ξ, e, φ, ?_, ?_, ?_, ?_⟩
  · exact Over.OverMorphism.ext h0
  · exact evalCycle_clause2_drop Y n β hβ T C π e φ f πS L φS θ hπ hφ heLeft hev
  · exact evalCycle_clause3 Y n β d T hM f _ e heLeft t
  · exact evalCycle_clause4 Y n β hβ d T C π hM hM' flat pure f _ φ πS L φS θ hπ hφ hev hE t

end HodgeAtoms.Stack

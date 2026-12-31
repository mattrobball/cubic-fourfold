module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_cast_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false in
/-- The rule that builds `Q` from `P`, applied to any map `p₂` and comparison `e₂` which are the
given ones after the source is identified with the Deligne--Mumford realization. -/
private theorem stableMapTransfer_property
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B : StackInGroupoids.{0}}
    (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hMe : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (p : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶ B.toSchPseudofunctor)
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      B.toSchPseudofunctor)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory))
    (iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hiC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (eπ : ∀ T, (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app T ≅
        ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
    (hπ : ∀ {a b} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ◁ (eπ b).hom ≫
          (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
        ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
        (eπ a).hom ▷ (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)).comp
            catULift.{1}).map f)
    (ep : ∀ T, (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
        ((TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
          (liftStrongTrans.{1}
              ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
            markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫ liftStrongTrans.{1} iC).app T)
    (hp' : ∀ {a b} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ◁ (ep b).hom ≫
          (((TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
            (liftStrongTrans.{1}
                ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
              markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫
                liftStrongTrans.{1} iC).naturality f).hom =
        ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).naturality f).hom ≫
        (ep a).hom ▷ (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))).comp
            catULift.{1}).map f)
    (hRep : IsRepresentableWith (fun _ _ _ => True) p)
    (hCart : twoFibreProductObjectwiseCartesian p q)
    (p₂ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (e₂ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp₂ : HEq p₂ p) (he₂ : HEq e₂ eAbs)
    {P : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    {Q : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (_h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (_iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      P p q →
      IsAlgebraicStack B → IsAlgebraicStack C →
      IsRepresentableWith (fun _ _ _ => True) p →
      IsRepresentableWith (HoldsViaSome @Flat) q →
      twoFibreProductObjectwiseCartesian p q →
      IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU →
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) →
      (∀ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme),
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F →
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) →
      (∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        let y : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T.left⟩ :=
          (eAbs.app ⟨op T.left⟩).toFunctor.obj ((iU.app ⟨op T⟩).toFunctor.obj x)
        let z : C.toSchPseudofunctor.obj ⟨op T.left⟩ :=
          ((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T.left⟩).toFunctor.obj y
        ((h.app ⟨op T.left⟩).toFunctor.obj z).down.as = T.hom) →
      Q p q h iU eAbs)
    (hAlgB : IsAlgebraicStack B)
    (hAlgC : IsAlgebraicStack (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    (hFlat : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hP : P (B := B) (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) p₂ q) :
    Q (B := B) (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) p₂ q (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase iU e₂ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := stableMapTransfer_comparison_data Y n β hCG hCS hMe p q iM iC iU eAbs hiM hiC hiU heAbs eπ hπ
    ep hp' hRep hCart p₂ e₂ hp₂ he₂
  exact hPQ (B := B) (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    p₂ q (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase
    iU e₂ hP hAlgB hAlgC h₁ hFlat h₂ hiU h₃ h₄ h₅

set_option cleanup.letToHave false in
/-- Transfer a comparison witness carrying a geometric extra property `P` to a comparison
witness with no extra property on the square and the absolute-target comparison property
`Q`, given a rule that builds `Q` from `P` and the comparison data. -/
theorem stableMapUniversalSquareWith_transfer_of_extra
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    {Q : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (_h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (_iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      P p q →
      IsAlgebraicStack B → IsAlgebraicStack C →
      IsRepresentableWith (fun _ _ _ => True) p →
      IsRepresentableWith (HoldsViaSome @Flat) q →
      twoFibreProductObjectwiseCartesian p q →
      IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU →
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) →
      (∀ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme),
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F →
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) →
      (∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        let y : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T.left⟩ :=
          (eAbs.app ⟨op T.left⟩).toFunctor.obj ((iU.app ⟨op T⟩).toFunctor.obj x)
        let z : C.toSchPseudofunctor.obj ⟨op T.left⟩ :=
          ((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T.left⟩).toFunctor.obj y
        ((h.app ⟨op T.left⟩).toFunctor.obj z).down.as = T.hom) →
      Q p q h iU eAbs)
    (h : stableMapUniversalSquareWith Y n β (some P)) :
    stableMapUniversalSquareWith Y n β none (some Q) := by
  classical
  rcases (stableMapUniversalSquareWith_eq Y n β (some P) none none).mp h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve,
    ib, ip, iq, hData⟩
  rcases hData with ⟨hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful,
    hRepP, hRepQ, hFamily, hComparison, hP⟩
  rcases hComparison with ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNat, hpNat, hSliceU, hAbsEquiv, hCell⟩
  refine (stableMapUniversalSquareWith_eq Y n β none (some Q) none).mpr
    ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve,
    ib, ip, iq, hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful,
    hRepP, hRepQ, hFamily, ?_⟩
  refine ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNat, hpNat, hSliceU, hAbsEquiv, ?_⟩
  refine ⟨hCell, ?_⟩
  letI := degreeStableMapProperty_isClosed Y n β
  have hMe := (degreeForgetfulMorphism_realization Y n β).symm
  refine stableMapTransfer_property Y n β
    (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    hCG hCS hMe p q iM iC iU eAbs ?a1 ?a2 ?a3 ?a4 eπ ?b1 ep' ?b2 ?c1 ?c2
    _ _ ?d1 ?d2 hPQ ?e1 ?e2 ?e3 ?e4
  case a1 => exact hSliceM
  case a2 => exact hSliceC
  case a3 => exact hSliceU
  case a4 => exact hAbsEquiv
  case b1 => exact hπNat
  case b2 => exact hpNat
  case c1 => exact hRepP
  case c2 => exact hEquivalence
  case d1 => exact stableMapTransfer_eqRec_heq hMe p
  case d2 => exact cast_heq _ eAbs
  case e1 => exact hAlgB
  case e2 => exact hAlgC
  case e3 => exact hRepQ
  case e4 => exact hP

end HodgeAtoms.Stack

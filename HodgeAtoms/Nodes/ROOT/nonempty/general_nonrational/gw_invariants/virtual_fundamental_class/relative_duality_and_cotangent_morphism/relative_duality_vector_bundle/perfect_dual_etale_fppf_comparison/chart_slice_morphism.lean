module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import Mathlib.CategoryTheory.Sites.Over

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_ringed_upgrade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

private theorem equivalenceTerminalIso {A B : Type*} [Category A] [Category B]
    [HasTerminal A] [HasTerminal B] (e : A ≌ B) :
    Nonempty (e.functor.obj (⊤_ A) ≅ ⊤_ B) := by
  let h : IsTerminal (e.functor.obj (⊤_ A)) :=
    (IsTerminal.isTerminalIffObj e.functor (⊤_ A)).1 terminalIsTerminal
  exact ⟨h.uniqueUpToIso terminalIsTerminal⟩

@[reducible]
private noncomputable def myChartFunctor {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) :
    Sheaf J (Type w) ⥤ Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) where
  obj E := Over.mk (Limits.prod.snd : E ⨯ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶ _)
  map f := Over.homMk (Limits.prod.map f (𝟙 _))
  map_id E := by
    ext
    simp
  map_comp f g := by
    ext
    simp

private theorem myChartFunctor_map_left {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) {E E' : Sheaf J (Type w)} (φ : E ⟶ E') :
    ((myChartFunctor (J := J) U).map φ).left = Limits.prod.map φ (𝟙 _) := rfl

private theorem myChartFunctor_obj_hom {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) (E : Sheaf J (Type w)) :
    ((myChartFunctor (J := J) U).obj E).hom = Limits.prod.snd := rfl

private noncomputable def myDiagonalSection {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) :
    ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⟶
      (myChartFunctor U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
  (Over.mkIdTerminal.from _) ≫ Over.homMk (Limits.prod.lift (𝟙 _) (𝟙 _)) (by
    show Limits.prod.lift (𝟙 _) (𝟙 _) ≫ Limits.prod.snd = 𝟙 _
    simp)

private noncomputable def toOverIsoMyChart {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) :
    toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≅ myChartFunctor U :=
  NatIso.ofComponents
    (fun E => Over.isoMk
      (Limits.IsLimit.conePointUniqueUpToIso
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct E _)
        (limit.isLimit _))
      (by ext X s; simp [myChartFunctor, toOver]))
    (by
      intro E E' f
      have h1 : ∀ (A : Sheaf J (Type w)),
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct A
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (limit.isLimit _)).hom ≫
            Limits.prod.fst =
          CartesianMonoidalCategory.fst A ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        intro A
        rw [show Limits.prod.fst =
              limit.π (pair A ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
                ⟨WalkingPair.left⟩ from rfl,
          limit.conePointUniqueUpToIso_hom_comp]
        simp
      have h2 : ∀ (A : Sheaf J (Type w)),
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct A
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (limit.isLimit _)).hom ≫
            Limits.prod.snd =
          CartesianMonoidalCategory.snd A ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        intro A
        rw [show Limits.prod.snd =
              limit.π (pair A ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
                ⟨WalkingPair.right⟩ from rfl,
          limit.conePointUniqueUpToIso_hom_comp]
        simp
      refine Over.OverMorphism.ext ?_
      apply Limits.prod.hom_ext
      · simp only [Over.comp_left]
        change ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map f).left ≫
            (Limits.IsLimit.conePointUniqueUpToIso
              (CartesianMonoidalCategory.tensorProductIsBinaryProduct E'
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
              (limit.isLimit (pair E' ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom ≫
            Limits.prod.fst =
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct E
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (limit.isLimit (pair E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom ≫
            Limits.prod.map f (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            Limits.prod.fst
        simp only [← Category.assoc, h1]
        simp [toOver]
      · simp only [Over.comp_left]
        change ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map f).left ≫
            (Limits.IsLimit.conePointUniqueUpToIso
              (CartesianMonoidalCategory.tensorProductIsBinaryProduct E'
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
              (limit.isLimit (pair E' ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom ≫
            Limits.prod.snd =
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct E
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (limit.isLimit (pair E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom ≫
            Limits.prod.map f (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            Limits.prod.snd
        simp only [← Category.assoc, h2]
        simp [toOver])
private theorem toOverIsoMyChart_hom_left_comp_fst {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) (E : Sheaf J (Type w)) :
    ((toOverIsoMyChart (J := J) U).hom.app E).left ≫ Limits.prod.fst =
      CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
  change (Limits.IsLimit.conePointUniqueUpToIso
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct E _) (limit.isLimit _)).hom ≫
    Limits.prod.fst = _
  rw [show Limits.prod.fst =
        limit.π (pair E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⟨WalkingPair.left⟩ from
      rfl,
    limit.conePointUniqueUpToIso_hom_comp]
  simp

private noncomputable def chartSliceLs {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤
      Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) :=
  Over.post v.L ⋙ (Over.mapIso (asIso chartMap)).functor

private noncomputable def chartSliceRs {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) ⥤
      Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
  (Over.mapIso (asIso chartMap)).inverse ⋙ Over.post v.R ⋙
    Over.pullback (v.adj.unit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))

private noncomputable def chartSliceLsAdj {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    chartSliceLs v U V chartMap ⊣ chartSliceRs v U V chartMap := by
  dsimp [chartSliceLs, chartSliceRs]
  exact (Over.postAdjunctionLeft v.adj).comp (Over.mapIso (asIso chartMap)).toAdjunction

private theorem chartSliceLsForget {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    chartSliceLs v U V chartMap ⋙
        Over.forget ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
      Over.forget ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⋙ v.L := rfl

private theorem chartSliceLs_map_left {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap]
    {Z Z' : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))} (f : Z ⟶ Z') :
    ((chartSliceLs v U V chartMap).map f).left = v.L.map f.left := rfl

private noncomputable def chartSliceSquareIso {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    myChartFunctor U ⋙ chartSliceLs v U V chartMap ≅ v.L ⋙ myChartFunctor V := by
  haveI : PreservesFiniteLimits v.L := v.preservesFiniteLimits
  refine NatIso.ofComponents (fun E => ?_) ?_
  · haveI : PreservesLimit (pair E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) v.L :=
      inferInstance
    exact Over.isoMk
      (PreservesLimitPair.iso v.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≪≫
        prod.mapIso (Iso.refl _) (asIso chartMap))
      (by simp [myChartFunctor, chartSliceLs, prodComparison])
  · intro E E' φ
    refine Over.OverMorphism.ext ?_
    apply Limits.prod.hom_ext
    · simp only [Over.comp_left]
      change (v.L.map (Limits.prod.map φ (𝟙 _)) ≫
          ((PreservesLimitPair.iso v.L E' ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫
            Limits.prod.map (𝟙 _) chartMap)) ≫ Limits.prod.fst =
        ((PreservesLimitPair.iso v.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫
          Limits.prod.map (𝟙 _) chartMap) ≫
          Limits.prod.map (v.L.map φ) (𝟙 _) ≫ Limits.prod.fst
      simp [prodComparison]
      rw [← Functor.map_comp, ← Functor.map_comp, Limits.prod.map_fst]
    · simp only [Over.comp_left]
      change (v.L.map (Limits.prod.map φ (𝟙 _)) ≫
          ((PreservesLimitPair.iso v.L E' ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫
            Limits.prod.map (𝟙 _) chartMap)) ≫ Limits.prod.snd =
        ((PreservesLimitPair.iso v.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫
          Limits.prod.map (𝟙 _) chartMap) ≫
          Limits.prod.map (v.L.map φ) (𝟙 _) ≫ Limits.prod.snd
      simp [prodComparison]
      rw [← Category.assoc (v.L.map (Limits.prod.map φ (𝟙 _))) (v.L.map Limits.prod.snd)
        chartMap, ← Functor.map_comp, Limits.prod.map_snd, Category.comp_id]
private theorem chartSliceSquareIso_hom_app_left {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap]
    (E : Sheaf J (Type w))
    [PreservesLimit (pair E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) v.L] :
    ((chartSliceSquareIso v U V chartMap).hom.app E).left =
      (PreservesLimitPair.iso v.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫
        Limits.prod.map (𝟙 _) chartMap := rfl

private theorem chartSliceLs_obj_hom {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap]
    (Z : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    ((chartSliceLs v U V chartMap).obj Z).hom = v.L.map Z.hom ≫ chartMap := rfl

private theorem chartCanonicalSection {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] (U : C)
    (rEt : GeometricMorphism J (J.over U))
    (eEt : rEt.L ≅ J.overPullback (Type w) U)
    (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rEt.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (hSectionEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hTop : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w))) ≅
      ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) :
    hTop.inv ≫ (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
        (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
      ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
        toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      myDiagonalSection U := by
  haveI : IsIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
    have h : (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom =
        (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal).hom.left := by
      rw [← Over.w (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal).hom]
      simp
    rw [h]
    infer_instance
  have hinj : ∀ {F G : Sheaf J (Type w)} (i : F ≅ G) (V : Cᵒᵖ) {a b : F.obj.obj V},
      i.hom.hom.app V a = i.hom.hom.app V b → a = b := by
    intro F G i V a b hab
    have h := congrArg (i.inv.hom.app V) hab
    have e1 : ∀ x, i.inv.hom.app V (i.hom.hom.app V x) = x := by
      intro x
      have hx : ((i.hom ≫ i.inv).hom.app V) x = x := by
        rw [Iso.hom_inv_id]
        rfl
      exact hx
    rw [e1, e1] at h
    exact h
  have hnat : ∀ {P Q : Cᵒᵖ ⥤ Type w} (φ : P ⟶ Q) (V : Cᵒᵖ) (s : P.obj V),
      ((presheafToSheaf J (Type w)).map φ).hom.app V ((toSheafify J P).app V s) =
        (toSheafify J Q).app V (φ.app V s) := by
    intro P Q φ V s
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J φ) V) s).symm
  have hnat2 : ∀ (F : Sheaf J (Type w)) (V : Cᵒᵖ) (s : F.obj.obj V),
      ((sheafificationAdjunction J (Type w)).counit.app F).hom.app V
        ((toSheafify J F.obj).app V s) = s := by
    intro F V s
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafificationAdjunction J (Type w)).right_triangle_components F) V) s
  have hTopHom : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w)))).hom =
      hTop.hom.left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
    (Over.w hTop.hom).symm
  have hinvhomleft : hTop.inv.left ≫ hTop.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  refine Over.OverMorphism.ext ?_
  simp only [Over.comp_left, myDiagonalSection, Over.mkIdTerminal_from_left,
    Over.homMk_left]
  apply Limits.prod.hom_ext
  · have hκfst : (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
          toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
        Limits.prod.fst =
      (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
          ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
      calc (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
              toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
            Limits.prod.fst =
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
            ((toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left) ≫
            Limits.prod.fst := rfl
        _ = ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
            (((toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
              Limits.prod.fst) := Category.assoc _ _ _
        _ = ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
            CartesianMonoidalCategory.fst _ _ := by
          rw [toOverIsoMyChart_hom_left_comp_fst]
        _ = (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
          Stacks.CategoryTheory.OverShriek.left_overPullbackCompSheafFunctorToOverIso_hom_app_comp_fst J _
    simp only [Over.comp_left, Category.assoc, hκfst, Limits.prod.lift_fst, Category.comp_id]
    apply (cancel_epi ((asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).inv)).1
    have hinvhom : (asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).inv ≫
        (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom = 𝟙 _ := by
      simpa using Iso.inv_hom_id (asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom)
    rw [hinvhom]
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).property
    ext V s
    set x := (((asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).inv).hom.app V ((toSheafify J (yoneda.obj U)).app V s)) with hx
    have hhom : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
          (⊤_ (Sheaf (J.over U) (Type w)))).hom =
        (presheafToSheaf J (Type w)).map (Stacks.CategoryTheory.OverShriek.presheafToYoneda
          ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) := by
      simp [Stacks.CategoryTheory.OverShriek.sheafFunctorToOver, Stacks.CategoryTheory.OverShriek.presheafFunctorToOver,
        CategoryTheory.Functor.toOver, CategoryTheory.Functor.toCostructuredArrow]
      congr 1
    have hstep1 : hTop.inv.left.hom.app V
          (((asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).inv).hom.app V
            ((toSheafify J (yoneda.obj U)).app V s)) =
        (toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
          (⊤_ (Sheaf (J.over U) (Type w)))))).app V ⟨s, ((terminalIsTerminal.isTerminalObj (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s))) (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit)⟩ := by
      haveI : IsIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
          (⊤_ (Sheaf (J.over U) (Type w)))).hom := by
        rw [hTopHom]
        infer_instance
      apply hinj (asIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w)))).hom) V
      have hleft : ((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj (⊤_ (Sheaf (J.over U) (Type w))))).hom).hom.app V
          (hTop.inv.left.hom.app V x) =
          (toSheafify J (yoneda.obj U)).app V s := by
        have hw : ((hTop.hom.left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).hom.app V)
            (hTop.inv.left.hom.app V x) =
          ((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj (⊤_ (Sheaf (J.over U) (Type w))))).hom).hom.app V (hTop.inv.left.hom.app V x) := by
          rw [Over.w hTop.hom]
        have hh : hTop.hom.left.hom.app V (hTop.inv.left.hom.app V x) = x := by
          have h2 : ((hTop.inv.left ≫ hTop.hom.left).hom.app V) x = x := by
            rw [hinvhomleft]
            rfl
          exact h2
        have hi : (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.hom.app V x =
            (toSheafify J (yoneda.obj U)).app V s := by
          have h3 : ((((asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).inv ≫
                (asIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).hom).hom.app V)
              ((toSheafify J (yoneda.obj U)).app V s)) =
            (toSheafify J (yoneda.obj U)).app V s := by
            rw [Iso.inv_hom_id]
            rfl
          exact h3
        calc ((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj (⊤_ (Sheaf (J.over U) (Type w))))).hom).hom.app V (hTop.inv.left.hom.app V x)
            = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.hom.app V
                (hTop.hom.left.hom.app V (hTop.inv.left.hom.app V x)) := hw.symm
          _ = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.hom.app V x := by rw [hh]
          _ = (toSheafify J (yoneda.obj U)).app V s := hi
      show (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
            (⊤_ (Sheaf (J.over U) (Type w)))).hom).hom.app V (hTop.inv.left.hom.app V x) =
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
            (⊤_ (Sheaf (J.over U) (Type w)))).hom).hom.app V
            ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
              (⊤_ (Sheaf (J.over U) (Type w)))))).app V ⟨s, ((terminalIsTerminal.isTerminalObj (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s))) (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit)⟩)
      exact hleft.trans (by
        rw [hhom]
        exact (congrArg (fun y => (toSheafify J (yoneda.obj U)).app V y) rfl).symm.trans
          (hnat (Stacks.CategoryTheory.OverShriek.presheafToYoneda ((sheafToPresheaf (J.over U) (Type w)).obj
            (⊤_ (Sheaf (J.over U) (Type w))))) V ⟨s, ((terminalIsTerminal.isTerminalObj (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s))) (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit)⟩).symm)
    have hmap : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
          (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).left =
        (presheafToSheaf J (Type w)).map ((Stacks.CategoryTheory.OverShriek.presheafFunctor (U := U)).map
          ((sheafToPresheaf (J.over U) (Type w)).map
            (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) := by
      simp [Stacks.CategoryTheory.OverShriek.sheafFunctorToOver, Stacks.CategoryTheory.OverShriek.presheafFunctorToOver,
        CategoryTheory.Functor.toOver, CategoryTheory.Functor.toCostructuredArrow]
    have hstep2 : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
          (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).left).hom.app V
        ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
          (⊤_ (Sheaf (J.over U) (Type w)))))).app V ⟨s, ((terminalIsTerminal.isTerminalObj (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s))) (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit)⟩) =
        (toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
          ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V
          ⟨s, (toSheafify J (yoneda.obj U)).app V s⟩ := by
      rw [hmap]
      exact (hnat _ V _).trans (congrArg (fun y => (toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V y)
        (congrArg (Sigma.mk s) (hSectionEt (Over.mk s) ((terminalIsTerminal.isTerminalObj (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s))) (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit))))
    have hcomp : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
          ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
        (sheafificationAdjunction J (Type w))).counit.app
        ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
      have e1 : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          (Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app ((sheafToPresheaf (J.over U) (Type w)).obj
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
          ((Over.forget U).sheafPullback (Type w) (J.over U) J).map
            ((sheafificationAdjunction (J.over U) (Type w)).counit.app
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) := rfl
      have step1 : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        (Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app ((sheafToPresheaf (J.over U) (Type w)).obj
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
          (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
            ((sheafificationAdjunction (J.over U) (Type w)).counit.app
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
        (congrArg (· ≫ ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) e1).trans (Category.assoc _ _ _)
      have step2 : (Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app ((sheafToPresheaf (J.over U) (Type w)).obj
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
              ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          (Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app ((sheafToPresheaf (J.over U) (Type w)).obj
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (((sheafificationAdjunction (J.over U) (Type w)).comp
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J)).counit.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
        congrArg ((Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app ((sheafToPresheaf (J.over U) (Type w)).obj
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ·)
          (Adjunction.comp_counit_app (adj₁ := sheafificationAdjunction (J.over U) (Type w))
            (adj₂ := (Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J)
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).symm
      rw [step1, step2]
      simp only [Stacks.CategoryTheory.OverShriek.sheafifyNatIso, Adjunction.leftAdjointUniq_inv_app]
      exact Adjunction.leftAdjointUniq_hom_app_counit _ _ _
    have hstep3 : ∀ t : (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
          ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).obj V,
        t.2 = (toSheafify J (yoneda.obj U)).app V s →
        (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app V
            ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V t)) =
          (toSheafify J (yoneda.obj U)).app V s := by
      intro t ht
      have h2 : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V)
          ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V t) =
        (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
            (sheafificationAdjunction J (Type w))).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V
          ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V t) := by
        exact congrArg (fun α => α.hom.app V ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V t)) hcomp
      refine h2.trans ?_
      rw [Adjunction.comp_counit_app]
      show ((sheafificationAdjunction J (Type w)).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V
          (((presheafToSheaf J (Type w)).map
            ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).counit.app
              ((sheafToPresheaf J (Type w)).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom.app V
            ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).app V t)) =
        (toSheafify J (yoneda.obj U)).app V s
      refine (congrArg (fun y => ((sheafificationAdjunction J (Type w)).counit.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V y)
        (hnat ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).counit.app
          ((sheafToPresheaf J (Type w)).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) V t)).trans ?_
      have hpc : ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).counit.app
            ((sheafToPresheaf J (Type w)).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).app V t = t.2 := rfl
      rw [hpc, ht]
      exact hnat2 _ V _
    exact (congrArg (fun y => (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).left ≫ (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app V y) hstep1).trans
      ((congrArg (fun y => ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) |>.hom.app V
        (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app V y)) hstep2).trans
        (hstep3 _ rfl))

  · have hsnd : (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
          toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
        Limits.prod.snd =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
      have hw := Over.w (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
        toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
      rwa [myChartFunctor_obj_hom] at hw
    simp only [Over.comp_left, Category.assoc, hsnd, Over.w ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
      (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))), hTopHom,
      Limits.prod.lift_snd, Category.comp_id]
    simp only [← Category.assoc, hinvhomleft, Category.id_comp]
private theorem chartDiagonalTransport {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (v : GeometricMorphism J K) (U : C) (V : D)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap] :
    (chartSliceLs v U V chartMap).map (myDiagonalSection U) ≫
        (chartSliceSquareIso v U V chartMap).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
        (myChartFunctor V).map chartMap =
      terminal.from _ ≫ myDiagonalSection V := by
  haveI : PreservesFiniteLimits v.L := v.preservesFiniteLimits
  have hterm : (terminal.from ((chartSliceLs v U V chartMap).obj
        (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).left ≫
        (⊤_ (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))).hom =
      ((chartSliceLs v U V chartMap).obj
        (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).hom := Over.w _
  refine Over.OverMorphism.ext ?_
  apply Limits.prod.hom_ext <;>
    simp only [Over.comp_left, chartSliceSquareIso_hom_app_left, myChartFunctor_map_left,
      Over.homMk_left, PreservesLimitPair.iso_hom] <;>
    simp [myDiagonalSection, myChartFunctor_obj_hom, chartSliceLs, prodComparison,
      chartSliceLs_map_left, chartSliceLs_obj_hom, Over.mkIdTerminal_from_left, hterm]
  · ext X s
    simp
    congr 1
    show ((v.L.map (Limits.prod.lift (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom) ≫
        v.L.map Limits.prod.fst).hom.app X) s =
      ((v.L.map (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).hom.app X) s
    rw [← Functor.map_comp, Limits.prod.lift_fst]
  · ext X s
    simp
    congr 1
    show ((v.L.map (Limits.prod.lift (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom) ≫
        v.L.map Limits.prod.snd).hom.app X) s =
      ((v.L.map (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).hom.app X) s
    rw [← Functor.map_comp, Limits.prod.lift_snd]
/-- Given a ringed-topos morphism `v`, an isomorphism between the corresponding
sheafified representables, and compatible ringed projections and tautological sections,
restriction to slices gives a ringed morphism and an invertible 2-morphism over `v` that
carries the section at `U` to the one at `V`. -/
@[blueprint "chart_slice_morphism"]
theorem chartSliceMorphism
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (U : C) (V : D)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    [IsIso chartMap]
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (eEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rEt.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      rFl.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (hRingEt : (underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hRingFl : (underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
      (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T))
    (hSectionEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hSectionFl : ∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
        ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom) :
    ∃ (vA : Sheaf.RingedToposMorphism (R.over U) (T.over V))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vA)
        (Sheaf.RingedToposMorphism.comp v rFl)),
      vA.geometric.L.map tEt ≫
          square.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
        rFl.geometric.L.map chartMap =
        terminal.from _ ≫ tFl := by
  obtain ⟨hTopA⟩ := equivalenceTerminalIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence)
  obtain ⟨hTopB⟩ := equivalenceTerminalIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence)
  have hCanA := chartCanonicalSection U rEt.geometric eEt tEt hSectionEt hTopA
  have hCanB := chartCanonicalSection V rFl.geometric eFl tFl hSectionFl hTopB
  haveI : PreservesFiniteLimits v.geometric.L := v.geometric.preservesFiniteLimits
  haveI : PreservesFiniteLimits (Over.mapIso (asIso chartMap)).functor :=
    inferInstance
  haveI : PreservesFiniteLimits (Over.post v.geometric.L (X :=
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) :=
    PreservesFiniteLimits.overPost
  haveI : PreservesFiniteLimits (chartSliceLs v.geometric U V chartMap) :=
    comp_preservesFiniteLimits (Over.post v.geometric.L) ((Over.mapIso (asIso chartMap)).functor)
  let vAgeom : GeometricMorphism (J.over U) (K.over V) :=
    { L := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J) ⋙
        chartSliceLs v.geometric U V chartMap ⋙
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse
      R := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K) ⋙
        chartSliceRs v.geometric U V chartMap ⋙
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).inverse
      adj := (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).toAdjunction.comp
        (chartSliceLsAdj v.geometric U V chartMap)).comp
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).symm.toAdjunction }
  let alphaGeoIso : GeometricMorphism.Iso (GeometricMorphism.comp rEt.geometric vAgeom)
      (GeometricMorphism.comp v.geometric rFl.geometric) :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
    ((Functor.isoWhiskerRight eEt vAgeom.L) ≪≫
    (Functor.isoWhiskerRight ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U)
      (chartSliceLs v.geometric U V chartMap ⋙ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse)) ≪≫
    (Functor.isoWhiskerRight (chartSliceSquareIso v.geometric U V chartMap)
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse) ≪≫
    (Functor.isoWhiskerLeft v.geometric.L
      (Functor.isoWhiskerRight ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).symm
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse)) ≪≫
    (Functor.isoWhiskerLeft (v.geometric.L ⋙ K.overPullback (Type w) V)
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.symm) ≪≫
    (Functor.rightUnitor (v.geometric.L ⋙ K.overPullback (Type w) V)) ≪≫
    (Functor.isoWhiskerLeft v.geometric.L eFl.symm))
  obtain ⟨sliceStructureMap, hStructure⟩ :=
    chartSliceRingedUpgrade R T v U V rEt rFl eEt eFl
      hRingEt hRingFl vAgeom alphaGeoIso
  let vA : Sheaf.RingedToposMorphism (R.over U) (T.over V) :=
    ⟨vAgeom, sliceStructureMap⟩
  have hStructure' :
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison alphaGeoIso).hom.app R ≫
          (Sheaf.RingedToposMorphism.comp v rFl).structureMap =
        (Sheaf.RingedToposMorphism.comp rEt vA).structureMap := by
    simpa [vA, Sheaf.RingedToposMorphism.comp] using hStructure
  let square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vA)
      (Sheaf.RingedToposMorphism.comp v rFl) :=
    ⟨alphaGeoIso, hStructure'⟩
  refine ⟨vA, square, ?_⟩
  change vAgeom.L.map tEt ≫
    alphaGeoIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      rFl.geometric.L.map chartMap = terminal.from _ ≫ tFl
  have hseg : eFl.inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        rFl.geometric.L.map chartMap ≫
        eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
      (K.overPullback (Type w) V).map chartMap := by
    rw [← Category.assoc, ← eFl.inv.naturality chartMap, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  have hclaim : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
        (terminal.from (vAgeom.L.obj (⊤_ (Sheaf (J.over U) (Type w))))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
          ((chartSliceLs v.geometric U V chartMap).obj
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj
              (⊤_ (Sheaf (J.over U) (Type w))))) ≫
        terminal.from ((chartSliceLs v.geometric U V chartMap).obj
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
        hTopB.inv := by
    apply (cancel_mono hTopB.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact terminalIsTerminal.hom_ext _ _
  have hfunA : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor =
      Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J := rfl
  have hfunB : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor =
      Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K := rfl
  have hX : (chartSliceLs v.geometric U V chartMap).map hTopA.inv ≫
        ((chartSliceLs v.geometric U V chartMap).map
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
              (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
          (chartSliceLs v.geometric U V chartMap).map
            (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          (chartSliceSquareIso v.geometric U V chartMap).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
          (myChartFunctor V).map chartMap) =
      (chartSliceLs v.geometric U V chartMap).map hTopA.inv ≫
        (terminal.from _ ≫ (hTopB.inv ≫
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
            (tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
            ((presheafToSheaf K (Type w)).obj (yoneda.obj V))))) := by
    calc (chartSliceLs v.geometric U V chartMap).map hTopA.inv ≫
          ((chartSliceLs v.geometric U V chartMap).map
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
                (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (chartSliceLs v.geometric U V chartMap).map
              (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            (chartSliceSquareIso v.geometric U V chartMap).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
            (myChartFunctor V).map chartMap)
        = (chartSliceLs v.geometric U V chartMap).map (myDiagonalSection U) ≫
            (chartSliceSquareIso v.geometric U V chartMap).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
            (myChartFunctor V).map chartMap := by
          rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, hCanA]
      _ = terminal.from _ ≫ myDiagonalSection V :=
          chartDiagonalTransport v.geometric U V chartMap
      _ = terminal.from _ ≫ (hTopB.inv ≫
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
              (tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
            (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
              ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))) :=
          congrArg (terminal.from _ ≫ ·) hCanB.symm
      _ = (chartSliceLs v.geometric U V chartMap).map hTopA.inv ≫
            (terminal.from _ ≫ (hTopB.inv ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
                (tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
              (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
                ((presheafToSheaf K (Type w)).obj (yoneda.obj V))))) := by
          conv_rhs => rw [← Category.assoc]
          congr 1
          exact (terminalIsTerminal.hom_ext _ _).symm
  have hα : ((((Functor.isoWhiskerRight eEt vAgeom.L) ≪≫
  (Functor.isoWhiskerRight ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U)
    (chartSliceLs v.geometric U V chartMap ⋙ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse)) ≪≫
  (Functor.isoWhiskerRight (chartSliceSquareIso v.geometric U V chartMap)
    ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse) ≪≫
  (Functor.isoWhiskerLeft v.geometric.L
    (Functor.isoWhiskerRight ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).symm
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse)) ≪≫
  (Functor.isoWhiskerLeft (v.geometric.L ⋙ K.overPullback (Type w) V)
    ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.symm) ≪≫
  (Functor.rightUnitor (v.geometric.L ⋙ K.overPullback (Type w) V)) ≪≫
  (Functor.isoWhiskerLeft v.geometric.L eFl.symm))).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
    vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
        ((chartSliceLs v.geometric U V chartMap).map
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
        ((chartSliceSquareIso v.geometric U V chartMap).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
        ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app
          (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app
        ((K.overPullback (Type w) V).obj
          (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
      eFl.inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
    have hru : (Functor.rightUnitor (v.geometric.L ⋙ K.overPullback (Type w) V)).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = 𝟙 _ := rfl
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      CategoryTheory.Functor.isoWhiskerRight_hom, CategoryTheory.Functor.isoWhiskerRight_hom,
      CategoryTheory.Functor.isoWhiskerRight_hom, CategoryTheory.Functor.isoWhiskerLeft_hom,
      CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.whiskerRight_app,
      CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerLeft_app,
      CategoryTheory.Functor.isoWhiskerRight_hom, CategoryTheory.Functor.whiskerRight_app,
      Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, hru, Functor.comp_map, Functor.comp_map,
      Functor.comp_map, Category.id_comp]
    exact rfl
  have hα' : alphaGeoIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
          ((chartSliceLs v.geometric U V chartMap).map
            (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
          ((chartSliceSquareIso v.geometric U V chartMap).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map
          ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app
            (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app
          ((K.overPullback (Type w) V).obj
            (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
        eFl.inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := hα
  have hκnat : ∀ {X : Sheaf K (Type w)} (g : X ⟶ ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
      {W : Sheaf (K.over V) (Type w)} (h : W ⟶ (K.overPullback (Type w) V).obj X),
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
          (h ≫ (K.overPullback (Type w) V).map g) ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map h ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app X) ≫
        (myChartFunctor V).map g := by
    intro X g W h
    rw [Functor.map_comp, Category.assoc,
      show ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map ((K.overPullback (Type w) V).map g) ≫
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) =
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app X) ≫
          (myChartFunctor V).map g from
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.naturality g)]
  have htri : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
        (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
        (((K.overPullback (Type w) V) ⋙ Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) := by
    apply (cancel_epi (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
      (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.hom.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))))).1
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor_unitIso_comp _).symm
  have hα4core' : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))) ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
        ((myChartFunctor V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) := by
    rw [Category.assoc, htri, ← Category.assoc,
      show ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) =
        (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse ⋙
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) from rfl,
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.naturality,
      CategoryTheory.Functor.id_map, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hα4full : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ (myChartFunctor V).map chartMap =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
          ((myChartFunctor V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
        (myChartFunctor V).map chartMap := by
    rw [← Category.assoc
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))))
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ((myChartFunctor V).map chartMap),
      ← Category.assoc
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))))
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫ (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))
          ((myChartFunctor V).map chartMap),
      ← Category.assoc
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))))
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))))
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))),
      hα4core']
  have hLHS : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
        (vAgeom.L.map tEt ≫
          alphaGeoIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
          rFl.geometric.L.map chartMap) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
          (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
          ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
          ((chartSliceLs v.geometric U V chartMap).obj
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj
              (⊤_ (Sheaf (J.over U) (Type w))))) ≫
        (chartSliceLs v.geometric U V chartMap).map
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
            (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
        (chartSliceLs v.geometric U V chartMap).map
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        (chartSliceSquareIso v.geometric U V chartMap).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
        (myChartFunctor V).map chartMap := by
    rw [hα']
    calc ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt ≫ ((vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ eFl.inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ rFl.geometric.L.map chartMap) ≫
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
        = ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt ≫ (vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ eFl.inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ rFl.geometric.L.map chartMap ≫ (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))) ≫
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) := by
          rw [← Category.assoc, ← Functor.map_comp]
          congr 1
      _ = ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt ≫
            (vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
              ((K.overPullback (Type w) V).map chartMap))) ≫ (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) :=
          congrArg (fun β => ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt ≫
            (vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ β)) ≫ (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))) hseg
      _ = ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt ≫ vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
            (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (myChartFunctor V).map chartMap := by
          rw [Functor.map_comp]; simp only [← Category.assoc]; rw [Category.assoc, hκnat, ← Category.assoc, ← Functor.map_comp]; simp only [← Category.assoc]
      _ = ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map tEt) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map (eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) ≫
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app ((myChartFunctor V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (myChartFunctor V).map chartMap := by
          simp only [Functor.map_comp, ← Category.assoc]
          exact congrArg (· ≫ (myChartFunctor V).map chartMap) (by
            simp only [Category.assoc]
            rw [← Category.assoc (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).inv.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))) (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).unitIso.inv.app ((K.overPullback (Type w) V).obj (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))) (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))), hα4core'])
      _ = ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app ((chartSliceLs v.geometric U V chartMap).obj (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
            (chartSliceLs v.geometric U V chartMap).map ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map (tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
            (chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫ toOverIsoMyChart U).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ (chartSliceSquareIso v.geometric U V chartMap).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ (myChartFunctor V).map chartMap := by
          have hcompmap2 : ∀ {X Y : Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V))} (F : X ⟶ Y),
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map F) =
                ((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse ⋙ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor).map F) :=
            fun F => rfl
          have hv : ∀ {X Y Z : Sheaf (J.over U) (Type w)} (a : X ⟶ Y) (b : Y ⟶ Z),
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map a) ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (vAgeom.L.map b) =
                ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).inverse.map ((chartSliceLs v.geometric U V chartMap).map (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.map (a ≫ b)))) :=
            fun a b => by
              rw [← Functor.map_comp, ← Functor.map_comp]
              exact rfl
          simp only [← Category.assoc, ← Functor.map_comp, hv, hcompmap2]
          exact (congrArg (· ≫ (myChartFunctor V).map chartMap)
            ((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.naturality _))).trans (by
            simp only [CategoryTheory.Functor.id_map, ← Category.assoc, ← Functor.map_comp]
            exact rfl)
  have hRHS : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
        (terminal.from (vAgeom.L.obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫ tFl) ≫
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map
          (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
        (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
          ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app
          ((chartSliceLs v.geometric U V chartMap).obj
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj
              (⊤_ (Sheaf (J.over U) (Type w))))) ≫
        (terminal.from _ ≫ (hTopB.inv ≫
          (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).map
            (tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫
          (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app
            ((presheafToSheaf K (Type w)).obj (yoneda.obj V))))) := by
    simp only [← Functor.map_comp]
    rw [Functor.map_comp, hclaim]
    simp only [← Category.assoc]
    apply (cancel_mono (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))).2
    rw [Category.assoc ((((((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app ((chartSliceLs v.geometric U V chartMap).obj (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj (⊤_ (Sheaf (J.over U) (Type w)))))) ≫ (terminal.from ((chartSliceLs v.geometric U V chartMap).obj ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj (⊤_ (Sheaf (J.over U) (Type w))))))) ≫ hTopB.inv)) (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map tFl) (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))), ← Functor.map_comp]
    exact rfl
  have hinjB : ∀ {X Y : Sheaf (K.over V) (Type w)} {f g : X ⟶ Y},
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map f =
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map g → f = g := by
    intro X Y f g h
    exact (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).fullyFaithfulFunctor).homEquiv.injective h
  apply hinjB
  apply_fun (· ≫ ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫ (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))))
  dsimp only
  rw [hLHS, hRHS]
  apply (cancel_epi (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).counitIso.hom.app ((chartSliceLs v.geometric U V chartMap).obj (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence).functor.obj (⊤_ (Sheaf (J.over U) (Type w))))))).2
  apply (cancel_epi ((chartSliceLs v.geometric U V chartMap).map hTopA.inv)).1
  exact hX
  intro a b h
  exact (cancel_mono (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence).functor.map (eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))) ≫ (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso K) ≪≫ toOverIsoMyChart V).hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))))).1 h
end HodgeAtoms.Stack


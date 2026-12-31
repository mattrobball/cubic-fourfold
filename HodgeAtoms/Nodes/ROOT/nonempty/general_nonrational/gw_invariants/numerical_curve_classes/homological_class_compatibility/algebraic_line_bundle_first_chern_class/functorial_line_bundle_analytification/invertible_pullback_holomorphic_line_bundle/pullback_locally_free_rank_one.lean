module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.pullback_locally_free_rank_one.pullback_invertible_of_sheaf_morphism"]
theorem pullback_invertible_of_sheaf_morphism
    (Y : Over (Spec ↧ℂ)) (T : Type) [TopologicalSpace T]
    (a : TopCat.of T ⟶ Y.left.toTopCat)
    (O : TopCat.Sheaf CommRingCat (TopCat.of T))
    (φ_comm : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O) :
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of T)) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map a
      · exact coverPreserving_opens_map a
    let φ_Y : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology (TopCat.of T))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O) :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm
    letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_Y
    ∀ (L : Y.left.Modules),
      TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L →
      TauCeti.SheafOfModules.IsInvertible ((SheafOfModules.pullback φ_Y).obj L) := by
  intro φ_Y L hL
  let := hL
  let : CategoryTheory.RepresentablyFlat (Opens.map a) := instRepresentablyFlatOpensCarrierMap a
  let : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of T)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
  let : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L
  let R := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj O
  let : CategoryTheory.Limits.PreservesFiniteLimits (Opens.map a) :=
    CategoryTheory.preservesFiniteLimits_of_flat (Opens.map a)
  refine TauCeti.SheafOfModules.LocalTrivializations.isInvertible
    { I := t.I
      X := fun i ↦ (Opens.map a).obj (t.X i)
      coversTop := ?_
      iso := fun i ↦ ?_ }
  · have ht := (Opens.coversTop_iff _ _).mp t.coversTop
    apply (Opens.coversTop_iff _ _).mpr
    change IsOpenCover ((Opens.map a).obj ∘ t.X)
    change iSup ((Opens.map a).obj ∘ t.X) = ⊤
    rw [← Opens.map_iSup, ht.iSup_eq_top, Opens.map_top]

  · let V := t.X i
    let : CategoryTheory.Limits.PreservesFiniteLimits
        (Over.post (X := V) (Opens.map a)) := inferInstance
    let : CategoryTheory.RepresentablyFlat (Over.post (X := V) (Opens.map a)) :=
      CategoryTheory.flat_of_preservesFiniteLimits _
    let : (Over.post (X := V) (Opens.map a)).IsContinuous
        ((Opens.grothendieckTopology Y.left).over V)
        ((Opens.grothendieckTopology (TopCat.of T)).over ((Opens.map a).obj V)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreservingOfFlat _ _)
        ((coverPreserving_opens_map a).overPost V)
    let φ_V : Y.left.ringCatSheaf.over V ⟶
        ((Over.post (X := V) (Opens.map a)).sheafPushforwardContinuous RingCat
          ((Opens.grothendieckTopology Y.left).over V)
          ((Opens.grothendieckTopology (TopCat.of T)).over ((Opens.map a).obj V))).obj
          (R.over ((Opens.map a).obj V)) :=
      ((Opens.grothendieckTopology Y.left).overPullback RingCat V).map φ_Y
    let : (PresheafOfModules.pushforward φ_V.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    let : (SheafOfModules.pushforward φ_V).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_V
    -- Compare the right adjoints to restriction and pullback using preserved products.
    let e : ((SheafOfModules.pullback φ_Y).obj L).over ((Opens.map a).obj V) ≅
        (SheafOfModules.pullback φ_V).obj (L.over V) := by
      let S : Sheaf (Opens.grothendieckTopology Y.left) RingCat := Y.left.ringCatSheaf
      let F := Opens.map a
      let U := F.obj V
      let φ_Y' : S.obj ⟶ F.op ⋙ R.obj := φ_Y.hom
      let e : F ⋙ Over.star U ≅ Over.star V ⋙ Over.post F :=
        NatIso.ofComponents (fun W ↦
          Over.isoMk (asIso (Limits.prodComparison F V W)).symm (by
            apply Subsingleton.elim)) (by
            intro W Z f
            ext
            exact Subsingleton.elim _ _)
      let : (F ⋙ Over.star U).IsContinuous (Opens.grothendieckTopology Y.left)
          ((Opens.grothendieckTopology (TopCat.of T)).over U) :=
        Functor.isContinuous_comp F (Over.star U) _ (Opens.grothendieckTopology (TopCat.of T)) _
      let : (Over.star V ⋙ Over.post F).IsContinuous (Opens.grothendieckTopology Y.left)
          ((Opens.grothendieckTopology (TopCat.of T)).over U) :=
        Functor.isContinuous_comp (Over.star V) (Over.post F) _
          ((Opens.grothendieckTopology Y.left).over V) _
      let φ₁ : S ⟶ ((F ⋙ Over.star U).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left) ((Opens.grothendieckTopology (TopCat.of T)).over U)).obj
            (R.over U) := φ_Y ≫ (F.sheafPushforwardContinuous RingCat _ _).map
        (SheafOfModules.pushforwardOver (R := R) U)
      let φ₂ : S ⟶ ((Over.star V ⋙ Over.post F).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left) ((Opens.grothendieckTopology (TopCat.of T)).over U)).obj
            (R.over U) := SheafOfModules.pushforwardOver (R := S) V ≫
        ((Over.star V).sheafPushforwardContinuous RingCat _ _).map φ_V
      let eRight : SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U) ⋙
          SheafOfModules.pushforward φ_Y ≅
          SheafOfModules.pushforward φ_V ⋙
            SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := S) V) :=
        SheafOfModules.pushforwardComp φ_Y (SheafOfModules.pushforwardOver (R := R) U) ≪≫
          SheafOfModules.pushforwardCongr₂
            (F := Over.star V ⋙ Over.post F) (G := F ⋙ Over.star U)
            (S := R.over U) (φ := φ₁) (ψ := φ₂) e.symm (by
            dsimp only [φ₁, φ₂, φ_V]
            apply Sheaf.hom_ext
            apply NatTrans.ext
            funext W
            change φ_Y'.app W ≫
              R.obj.map (Limits.prod.snd : Limits.prod U (F.obj W.unop) ⟶ F.obj W.unop).op ≫
              R.obj.map (Limits.prodComparison F V W.unop).op =
                S.obj.map (Limits.prod.snd : Limits.prod V W.unop ⟶ W.unop).op ≫
                  φ_Y'.app (Opposite.op (Limits.prod V W.unop))
            rw [← R.obj.map_comp, ← op_comp, Limits.prodComparison_snd]
            exact (φ_Y'.naturality
              (Limits.prod.snd : Limits.prod V W.unop ⟶ W.unop).op).symm) ≪≫
          (SheafOfModules.pushforwardComp (SheafOfModules.pushforwardOver (R := S) V) φ_V).symm
      let eLeft := CategoryTheory.conjugateIsoEquiv
        ((SheafOfModules.overPushforwardOverAdj (R := S) V).comp
          (SheafOfModules.pullbackPushforwardAdjunction φ_V))
        ((SheafOfModules.pullbackPushforwardAdjunction φ_Y).comp
          (SheafOfModules.overPushforwardOverAdj (R := R) U))
      exact (eLeft.symm eRight.symm).app L
    exact (SheafOfModules.pullbackObjFreeIso φ_V PUnit).symm ≪≫
      (SheafOfModules.pullback φ_V).mapIso (t.iso i) ≪≫ e.symm

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.pullback_locally_free_rank_one"]
theorem pullback_locally_free_rank_one
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective Y.hom]
    [isContinuous :
      (Opens.map
          (TopCat.ofHom
            ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).IsContinuous
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ_Y : Y.left.ringCatSheaf ⟶
      ((Opens.map
          (TopCat.ofHom
            ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).sheafPushforwardContinuous
          RingCat (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin d → ℂ)) (ComplexPoint Y))))
    (hφ_Y : φ_Y =
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map
        (Classical.choose (exists_pointwiseEvaluationSheafMorphism Y d)))
    [isPresheafPushforwardRightAdjoint :
      (PresheafOfModules.pushforward
        φ_Y.hom).IsRightAdjoint]
    [isSheafPushforwardRightAdjoint :
      (SheafOfModules.pushforward φ_Y).IsRightAdjoint]
    (L : Y.left.Modules)
    (hL : TauCeti.SheafOfModules.IsInvertible
      (R := Y.left.ringCatSheaf) L) :
    TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.pullback φ_Y).obj L) := by
  subst φ_Y
  exact pullback_invertible_of_sheaf_morphism Y (ComplexPoint Y)
    (TopCat.ofHom
      ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)
    (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin d → ℂ)) (ComplexPoint Y))
    (Classical.choose (exists_pointwiseEvaluationSheafMorphism Y d)) L hL

end HodgeAtoms

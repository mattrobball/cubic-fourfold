module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_localization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_stabilize.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.virtual_roof
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product_map
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_associated_bundle
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_target_cartesian
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.restriction_of_flat
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The restricted action on the target, written with the identity marking of the torus. -/
theorem bigJFixed_target_action (b : T ⟶ T) (W : Over S) [ModObj (T).X W] :
    (b.hom.hom ⊗ₘ 𝟙 W) ≫ (((𝟙 T : T ⟶ T).hom.hom ▷ W) ≫ ModObj.smul (M := (T).X) (X := W)) =
      ((𝟙 T : T ⟶ T).hom.hom ▷ W) ≫
        (CategoryTheory.Mod.scalarRestriction b.hom.hom W).smul := by
  change (b.hom.hom ⊗ₘ 𝟙 W) ≫ ((𝟙 (T).X ▷ W) ≫ _) = (𝟙 (T).X ▷ W) ≫ ((b.hom.hom ▷ W) ≫ _)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp,
    MonoidalCategory.tensorHom_id]

/-- The action of an equivariant stack equal to a restricted one. -/
theorem restrictGroup_action_heq (ρ : T ⟶ T) (X Y : AffineEquivariantDMStack ℂ 1)
    (hY : X.restrictGroup ρ = Y) :
    HEq Y.action (X.action.restrictGroup (yonedaGrp.map ρ)) := by
  subst hY
  exact HEq.rfl

/-- An isogeny pulls the homogeneous natural virtual class back to that of
the restricted action, independently of the two mixed descents. -/
theorem bigJFixed_virtual_restriction (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X₀.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X₀.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    Nonempty (GeometricPoint M.X) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X₀.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v₀ := (r₀ : ℤ) - r₁
      let D := absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X₀.stack X₀.action)
      v₀ = gwVirtualDimension Y n β →
      ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X₀.comparisons v₀) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A) (w₀ : EquivariantChowGroup X₀ v₀),
        IsAbsoluteMixedObstructionDescent X₀ E A →
        w₀.val = (tequivariantVirtualFundamentalClass (show v₀ = 0 + (r₀ : ℤ) - r₁ by simp [v₀]) A H).val →
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      let D := absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X.stack X.action)
      v = gwVirtualDimension Y n β →
      ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A) (w : EquivariantChowGroup X v),
        IsAbsoluteMixedObstructionDescent X E A →
        w.val = (tequivariantVirtualFundamentalClass (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H).val →
        HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w := by
  intro hT X₀ M₀ act₀ base₀ hS₀ hGX₀ hGS₀ hX₀ a₀ ht₀ m₀ E₀ i₀ j₀ hn₀ hr₀ v₀ D₀ hv₀ A₀ H₀ w₀ hd₀ hw₀ b
  have he := bigJFixed_restrict_action Y b.val n β
  intro X M act base hS hGX hGS a ht m E i j hn hr v D hv A H w hd hw
  have hX : Nonempty (GeometricPoint M.X) := hX₀
  have hvv : v₀ = v := hv₀.trans hv.symm
  obtain ⟨κ, hκ⟩ := exists_identityEvaluationCocone T X₀.stack X₀.action
  -- standard pairs for the two actions, and the product pair over the first
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀.chowDimension - v₀ < ((N + 1 : ℕ) : ℤ) :=
    ⟨(M₀.chowDimension - v₀).toNat, by omega⟩
  have hN' : M.chowDimension - v < ((N + 1 : ℕ) : ℤ) := by
    rw [← hvv]
    exact hN
  let left := mkStandardStablePair (k := ℂ) (r := 1) v M.chowDimension (N + 1) hN'
  let right := mkStandardStablePair (k := ℂ) (r := 1) v₀ M₀.chowDimension (N + 1) hN
  have hdr : right.pair.dimension = N + 1 := mkStandardStablePair_rankOne_dimension _ _ _ _
  obtain ⟨R, cov, hR⟩ := exists_torusBorelRoof_associatedBundle 1 1 v M.chowDimension v₀
    M₀.chowDimension N N hN' hN b.val
  have hj : M.chowDimension - v < ((min left.codim right.codim : ℕ) : ℤ) := by
    rw [Nat.cast_min]
    refine lt_min left.stableRange ?_
    rw [← hvv]
    exact right.stableRange
  obtain ⟨c, l, g, hdc, hl, hla, hsm⟩ := exists_roofProductPair_map left right b.val v hj
    (s := left.pair.dimension) (Nat.add_comm _ _) R cov hR
  -- the two families of targets and the map between them
  obtain ⟨Z₀, cov₀, hass₀⟩ := hn₀.exists_associated_bundle hr₀ hd₀ right
  have hL₀ := hn₀.mixed_arrow hr₀ hd₀ right Z₀ cov₀ hass₀
  obtain ⟨Z, covZ, hass⟩ := @IsNaturalStableMapObstructionTheory.exists_associated_bundle
    Y T hT (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over) 1 (𝟙 T) n β act a m E hn v i j hr A hd c
  have hL := @IsNaturalStableMapObstructionTheory.mixed_arrow
    Y T hT (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over) 1 (𝟙 T) n β act a m E hn v i j hr A hd c Z covZ hass
  let := c.pair.torsorObject.act
  let := right.pair.torsorObject.act
  have : IsFppfGTorsor (G := (T).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (T).X) right.pair.torsorObject.π := right.pair.torsorObject.isTorsor
  obtain ⟨t, -, htc, htp⟩ := associatedBundle_map_isPullback (X := Y.over) hl hla
    (bigJFixed_target_action b.val Y.over) hass hass₀
  obtain ⟨δ, hδ⟩ := exists_changeGroupMap_of_eq b.val X₀ X he κ
  have hact : X.action = X₀.action.restrictGroup (yonedaGrp.map b.val) :=
    eq_of_heq (restrictGroup_action_heq b.val X₀ X he)
  obtain ⟨τ, flat, pure, cell, hval⟩ := @mixedVirtualClass_roof Y T T
    (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over) actY n β hT hT 1 1
    (𝟙 T) (𝟙 T) (Or.inl rfl) (Or.inl rfl) _ _ _ _ c right Z Z₀ covZ cov₀ _ _ _ hass
    (((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hass).1.map (Over.forget S))
    (((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hass₀).1.map (Over.forget S))
    b.val l t.left g.left (Over.w g) (htp.map (Over.forget S)) (congrArg Over.Hom.left hl) hla
    (congrArg Over.Hom.left htc) left.pair.dimension hsm
    ((X.comparisons v).mixedDM c) ((X₀.comparisons v₀).mixedDM right) κ hκ hact δ hδ
    _ _ _ _ (A₀.stageBase right) (A.stageBase c) (by omega) (by omega) (by omega)
    (A₀.diagram.stage right) (A.diagram.stage c) (A₀.stage right) (A.stage c) _ _ _ _
    (H₀.stage right) (H.stage c) hvv hL₀ hL
  refine equivariantChowRestriction_heq_of_flat b.val X₀ X he κ hκ hvv hX₀ hX c right τ flat
    left.pair.dimension pure (by omega) δ hδ cell w₀ w ?_
  rw [equivariantChowEval_apply, equivariantChowEval_apply, hw, hw₀,
    tequivariantVirtualFundamentalClass_val, tequivariantVirtualFundamentalClass_val]
  erw [rationalChowFlatPullback_reindex]
  refine (rationalChowReindex_heq _ _).trans (HEq.trans ?_ (rationalChowReindex_heq _ _).symm)
  exact (heq_of_eq hval.symm).trans (rationalChowReindex_heq _ _)

/-- After a finite change of parameter the original virtual class restricts
to a cycle with a component formula cleared by one coordinate power. -/
theorem bigJFixed_isogeny (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X₀.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X₀.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    Nonempty (GeometricPoint M.X) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X₀.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v₀ := (r₀ : ℤ) - r₁
      let D := absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X₀.stack X₀.action)
      v₀ = gwVirtualDimension Y n β →
      ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X₀.comparisons v₀) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A) (w₀ : EquivariantChowGroup X₀ v₀),
        IsAbsoluteMixedObstructionDescent X₀ E A →
        w₀.val = (tequivariantVirtualFundamentalClass (show v₀ = 0 + (r₀ : ℤ) - r₁ by simp [v₀]) A H).val →
    ∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      let D := absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X.stack X.action)
      v = gwVirtualDimension Y n β ∧
      ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A) (w : EquivariantChowGroup X v),
        IsAbsoluteMixedObstructionDescent X E A ∧
        w.val = (tequivariantVirtualFundamentalClass (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H).val ∧
        HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w ∧
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
          let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
          let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
          ∃ (x : ∀ c, LocalizedEquivariantChow (F c)) (d : ℕ) (y : ∀ c, equivariantChowTotalModule (F c)),
            (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
              X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
              E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
            (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ d) • x c =
              LocalizedEquivariantChow.tmul (F c) 1 (y c)) ∧
            (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ d)
                (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v w) =
              ∑ c, equivariantChowTotalMap (F c) X id
                (equivariantChowPushforward (F c) X (I c).equivariant (I c).proper) (y c) := by
  intro hT X₀ M₀ act₀ base₀ hS₀ hGX₀ hGS₀ hX a t m₀ E₀ i₀ j₀ hn₀ hr₀ v₀ D₀ hv₀ A₀ H₀ w₀ hd₀ hw₀
  obtain ⟨b, hb⟩ := bigJFixed_stabilize_of_closed X₀
    (stableMapFixedStack_closedImmersion 1 Y n β) (by
      intro b
      have he := bigJFixed_restrict_action Y b.val n β
      let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      have h := stableMapFixedStack_closedImmersion 1 Y n β
      dsimp only at he h
      dsimp only [X₀]
      rw [he]
      exact h)
  have he := bigJFixed_restrict_action Y b.val n β
  have cmp := bigJFixed_virtual_restriction Y n β hX a t m₀ E₀ i₀ j₀ hn₀ hr₀ hv₀ A₀ H₀ w₀ hd₀ hw₀ b
  refine ⟨b, ?_⟩
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  dsimp only at he hb
  rw [he] at hb
  obtain ⟨R, hs⟩ := hb
  obtain ⟨actS, ht, m, E, i, j, hn, hr, hv, A, H, w, hd, hw, h⟩ :=
    bigJFixed_stable_localization Y n β R hX hs
  exact ⟨R, hs, actS, ht, m, E, i, j, hn, hr, hv, A, H, w, hd, hw,
    cmp actS ht m E i j hn.natural hr hv A H w hd hw, h⟩

end HodgeAtoms

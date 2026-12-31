module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow
public import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism_public.fixedFullObstructionWeightZeroMorphism
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.localized_sums
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.summand_restriction

/-!
# Restricting the weight-zero arrow to a component of the fixed stack
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

/-- The weight-zero arrow restricts on a component to the truncation of the full weight-zero arrow of
the component. -/
theorem MovingBundleResolution.exists_fixedArrow_restriction (R : MovingBundleResolution D)
    (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    (hφ : D.IsFullArrow φ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a) (desc : D.DescentOn F hF a)
    (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (W : SplitTorusWeightSummandsObjData 1 F hF.1 (D.complexOn F hF a) desc)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase)
    (C' : RelativeDmCotangentPresentation (OnBase F).toBase)
    (cellF : ((D.mapToAmbient F hF a).left ≫ D.space.toStackOver.toBase :
      (OnBase F).X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      (OnBase F).toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
    (cellt : ((D.mapToFixed F hF t).left ≫ D.fixed.toStackOver.toBase :
      (OnBase F).X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      (OnBase F).toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) :
    ∃ κ : W.summand 1 ≅ (dmStackDerivedPullback (D.mapToFixed F hF t).left D.inclusion.isDM.1
        hF.1).obj (R.moving.weights.summand 1),
      κ.hom ≫ restrictTruncatedArrow D.inclusion.isDM.1 hF.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
          (D.mapToFixed F hF t).left cellt C C' (R.fixedArrow C) =
        fixedFullObstructionWeightZeroMorphism (hX := D.space.isDM.1)
            (hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
            (hB := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
            (D.mapToAmbient F hF a).left
            (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) cellF
            D.theory.presentation C' φ W ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app (C'.cotangentObject hF.1
            (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) := by
  obtain ⟨κ, hκ⟩ := R.exists_summand_restriction F hF t a ha desc W hdesc C C'
    D.inclusionCell cellF cellt
  dsimp only at hκ
  refine ⟨κ, ?_⟩
  convert hκ.trans (truncated_summand_arrow (D.mapToAmbient F hF a).left D.space.isDM.1 hF.1 φ
    D.theory.phi ((D.isFullArrow_iff φ).mp hφ) (W.split 1).i _) using 1
  · simp only [restrictTruncatedArrow_eq, R.fixedArrow_eq, ← Category.assoc]
  · simp only [fixedFullObstructionWeightZeroMorphism, ← Category.assoc]

end HodgeAtoms

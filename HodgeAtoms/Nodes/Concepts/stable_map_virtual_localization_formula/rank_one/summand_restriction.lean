module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_truncated

/-!
# Restriction of a moving resolution to a component of the fixed stack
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

/-- The weight-zero summand of the restriction to a component is the restriction of the weight-zero
summand on the whole fixed stack, compatibly with the truncated obstruction arrows. -/
theorem MovingBundleResolution.exists_summand_restriction {k : Type} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a) (desc : D.DescentOn F hF a)
    (W : SplitTorusWeightSummandsObjData 1 F hF.1
      (D.complexOn F hF a) desc)
    (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase)
    (C' : RelativeDmCotangentPresentation (OnBase F).toBase) :
    let S := Spec (CommRingCat.of k)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hX := D.space.isDM.1
    let hL := D.inclusion.isDM.1
    let i := D.underlyingInclusion
    let V := R.moving.weights
    let tr := fun (Z : StackInGroupoids.{0}) =>
      (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)
    ∀ (cell : (i.left ≫ D.space.toStackOver.toBase : D.fixed.toStackOver.X.toSchPseudofunctor ⟶
          base.X.toSchPseudofunctor) ≅ D.fixed.toStackOver.toBase ≫ 𝟙 _)
      (cellF : ((D.mapToAmbient F hF a).left ≫ D.space.toStackOver.toBase : (OnBase F).X.toSchPseudofunctor ⟶
          base.X.toSchPseudofunctor) ≅ (OnBase F).toBase ≫ 𝟙 _)
      (cellt : ((D.mapToFixed F hF t).left ≫ D.fixed.toStackOver.toBase : (OnBase F).X.toSchPseudofunctor ⟶
          base.X.toSchPseudofunctor) ≅ (OnBase F).toBase ≫ 𝟙 _),
      let ψ := (V.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
        dmTruncatedPullback i.left hX hL D.theory.phi ≫
        (tr _).map (RelativeDmCotangentDescent hX hL hS hS D.space.toStackOver.toBase
          D.fixed.toStackOver.toBase i.left (𝟙 base.X.toSchPseudofunctor) cell
          D.theory.presentation C).val
      let ψ' := (W.split 1).i ≫ dmTruncatedPullback (D.mapToAmbient F hF a).left hX hF.1 D.theory.phi ≫
        (tr _).map (RelativeDmCotangentDescent hX hF.1 hS hS D.space.toStackOver.toBase
          (OnBase F).toBase (D.mapToAmbient F hF a).left (𝟙 base.X.toSchPseudofunctor) cellF
          D.theory.presentation C').val
      ∃ κ : W.summand 1 ≅ (dmStackDerivedPullback (D.mapToFixed F hF t).left hL hF.1).obj (V.summand 1),
        κ.hom ≫ dmTruncatedPullback (D.mapToFixed F hF t).left hL hF.1 ψ ≫
          (tr _).map (RelativeDmCotangentDescent hL hF.1 hS hS D.fixed.toStackOver.toBase
            (OnBase F).toBase (D.mapToFixed F hF t).left (𝟙 base.X.toSchPseudofunctor) cellt C C').val = ψ' := by
  dsimp only
  intro cell cellF cellt
  obtain ⟨c⟩ := D.nonempty_componentCell F hF t a ha
  obtain ⟨κ, hκ⟩ := R.exists_truncated_summandIso F hF a desc (D.mapToFixed F hF t)
    (D.mapToFixed F hF t).left rfl c W hdesc D.fixed.toStackOver.toBase C C' cell cellF cellt
  refine ⟨κ, ?_⟩
  with_reducible refine Eq.trans ?_ (hκ.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

end HodgeAtoms

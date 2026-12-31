module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_summand
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction

/-!
# The truncated obstruction arrow of the weight-zero summand on a component of the fixed stack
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

section

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)

variable (desc : D.DescentOn F hF a)

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Bs" => schemeStack (Spec (CommRingCat.of k))
local notation "hBs" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "tr(" Z ")" =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)

/-- The weight-zero summand of the restriction to a component is the pullback of the weight-zero
summand on the whole fixed stack, compatibly with the truncated obstruction arrows for any
structure map `l` of the fixed stack. The map `m` is the underlying map of `j`. -/
theorem MovingBundleResolution.exists_truncated_summandIso
    (j : StackOver.Hom (OnBase F) (OnBase D.inclusion.stack))
    (m : StackInGroupoids.Hom (OnBase F).X (OnBase D.inclusion.stack).X) (hm : m = j.left)
    (c : Cell((OnBase F).X, D.space.toStackOver.X;
      m.vcomp D.underlyingInclusion.left, (D.mapToAmbient F hF a).left))
    (W : SplitTorusWeightSummandsObjData 1 F hF.1 (D.complexOn F hF a) desc)
    (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (l : St (OnBase D.inclusion.stack).X ⟶ St Bs) (C : RelativeDmCotangentPresentation l)
    (C' : RelativeDmCotangentPresentation (OnBase F).toBase)
    (cell : (D.underlyingInclusion.left ≫ D.space.toStackOver.toBase :
      St (OnBase D.inclusion.stack).X ⟶ St Bs) ≅ l ≫ 𝟙 _)
    (cellF : ((D.mapToAmbient F hF a).left ≫ D.space.toStackOver.toBase : St (OnBase F).X ⟶ St Bs) ≅
      (OnBase F).toBase ≫ 𝟙 _)
    (cellt : (m ≫ l : St (OnBase F).X ⟶ St Bs) ≅
      (OnBase F).toBase ≫ 𝟙 _) :
    ∃ κ : W.summand 1 ≅ (dmStackDerivedPullback m D.inclusion.isDM.1
        hF.1).obj (R.moving.weights.summand 1),
      κ.hom ≫ dmTruncatedPullback m D.inclusion.isDM.1 hF.1
          ((R.moving.weights.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
            dmTruncatedPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1
              D.theory.phi ≫
            tr((OnBase D.inclusion.stack).X).map (RelativeDmCotangentDescent D.space.isDM.1
              D.inclusion.isDM.1 hBs hBs D.space.toStackOver.toBase
              l D.underlyingInclusion.left (𝟙 (St Bs)) cell
              D.theory.presentation C).val) ≫
          tr((OnBase F).X).map (RelativeDmCotangentDescent D.inclusion.isDM.1 hF.1 hBs hBs
            l (OnBase F).toBase m (𝟙 (St Bs)) cellt C C').val =
        (W.split 1).i ≫ dmTruncatedPullback (D.mapToAmbient F hF a).left D.space.isDM.1 hF.1
            D.theory.phi ≫
          tr((OnBase F).X).map (RelativeDmCotangentDescent D.space.isDM.1 hF.1 hBs hBs
            D.space.toStackOver.toBase (OnBase F).toBase (D.mapToAmbient F hF a).left (𝟙 (St Bs))
            cellF D.theory.presentation C').val := by
  subst hm
  obtain ⟨κ, hκ⟩ := R.exists_summandIso F hF a desc j c W hdesc
  refine ⟨κ, ?_⟩
  have h := truncatedArrow_restrict_summand_comp D.space.isDM.1 D.inclusion.isDM.1 hF.1 hBs
    j.left D.underlyingInclusion.left (D.mapToAmbient F hF a).left c cell cellt cellF
    D.theory.presentation C C' D.theory.phi (R.moving.weights.split 1).i
    (eqToIso D.restrictedComplex_spec).hom (W.split 1).i κ.hom (by
      with_reducible refine Eq.trans ?_ (hκ.trans ?_)
      · with_reducible rfl
      · with_reducible rfl)
  with_reducible refine Eq.trans ?_ (h.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

end

end HodgeAtoms

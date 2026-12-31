module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.point.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.proper
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.inclusion_of_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Each connected component of the stabilized fixed stack admits an equivariant closed
inclusion over evaluation. The ambient stable-map stack and all these components
with trivial action have proper structure morphisms to the equivariant point. -/
theorem stableMapFixedComponentGeometry
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∃ I : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c,
    let F := fun c => (⟨(I c).stack, trivialCoherentAction (yonedaGrp.obj T) (I c).stack.val,
      (I c).isDM⟩ : AffineEquivariantDMStack ℂ r)
    let pt := equivariantChowPoint (k := ℂ) r
    IsProperMorphismDMStacks X.isDM pt.isDM
      (coherentActionUnderlyingMap T X.stack X.action pt.stack pt.action (equivariantChowToPoint X)) ∧
    ∀ c, IsProperMorphismDMStacks (F c).isDM pt.isDM
      (coherentActionUnderlyingMap T (F c).stack (F c).action pt.stack pt.action
        (equivariantChowToPoint (F c))) := by
  intro S T hT X R s hs C
  have := (torusReparametrizations_isFiltered hT).1
  let I := fun c : C => Classical.choice
    (fixedComponentLocalizationInclusion_nonempty_of_closed X R
      (stableMapFixedStack_closedImmersion r Y n β R) hs c)
  refine ⟨I, ?_⟩
  intro F pt
  have hX : dmFiniteTypeProperStacks.IsProperStack X.toStackOver :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  let p := equivariantChowToPoint X
  have hp := properDMStack_hom_isProper X.isDM pt.isDM hX
    (coherentActionUnderlyingMap T X.stack X.action pt.stack pt.action p)
  refine ⟨hp, fun c => ?_⟩
  let i : (F c).action.action ⟶ X.action.action := (I c).equivariant
  obtain ⟨e⟩ := equivariantChowToPoint_iso (F c) (i ≫ p)
  obtain ⟨a⟩ := coherentActionUnderlyingMap_comp_iso T (F c).stack X.stack pt.stack
    (F c).action X.action pt.action i p (equivariantChowToPoint (F c)) e
  exact properDM_of_closed_comp (F c).isDM X.isDM pt.isDM
    (coherentActionUnderlyingMap T (F c).stack (F c).action X.stack X.action i)
    _ _ (I c).closed hp a

end HodgeAtoms

module

public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_differentials
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.change_group_base_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group

/-!
# The absolute term of a fixed component from cells along a change of groups

The squares of a change of groups give the restricted action squares of the component. Coherent
cells, a restricted descent and a moving linearization of the differentials along these squares give
the absolute localization term.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The action squares of the inclusion of the component along a change of groups `ρ` which is the
coordinate isogeny, for a cell `fix` over the target group and a comparison `θ` of action maps. -/
noncomputable def changeGroupSquares
    (ρ : (WTor).X ⟶ D.torus.val.X) (hρ : D.coordinateIsogeny = schemeStackMap ρ.left)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X
      D.space.toStackOver.X}
    (fix : Cell((groupSchemeActionProduct D.torus.val.X D.fixedStack).X, D.space.toStackOver.X;
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.fixedStack).vcomp D.fixedInclusion.left,
      (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X, D.space.toStackOver.X;
      aX, D.action.smul)) : D.ActionSquares where
  onProduct := (groupSchemeActionProductChangeGroup ρ D.fixedStack).vcomp
    (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left
  onProduct_group := by
    rw [hρ]
    show ((groupSchemeActionProductChangeGroup ρ D.fixedStack) ≫
        (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left) ≫
        (actFst (G := D.torus.val.X) D.space.toStackOver.toBase) =
      (actFst (G := (WTor).X) D.fixedStack.toBase) ≫ (schemeStackMap ρ.left)
    rw [Category.assoc, groupSchemeActionProductMap_left_fst]
    exact groupSchemeActionProductChangeGroup_fst ρ D.fixedStack
  projections := changeGroupProjectionCell (G := WTor) (T := D.torus.val) ρ D.inclusion.stack
    D.space.stack D.fixedInclusion
  fixing := changeGroupActionCell (G := WTor) (T := D.torus.val) ρ D.inclusion.stack D.space.stack
    D.fixedInclusion fix θ

/-- A descent restricted along the change of groups is restricted along its action squares. -/
theorem changeGroupSquares_isRestrictedDescent
    (ρ : (WTor).X ⟶ D.torus.val.X) (hρ : D.coordinateIsogeny = schemeStackMap ρ.left)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X
      D.space.toStackOver.X}
    (fix : Cell((groupSchemeActionProduct D.torus.val.X D.fixedStack).X, D.space.toStackOver.X;
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.fixedStack).vcomp D.fixedInclusion.left,
      (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X, D.space.toStackOver.X;
      aX, D.action.smul))
    (desc : D.RestrictedDescent)
    (hd : IsChangeGroupDescent (G := WTor) (T := D.torus.val) ρ D.inclusion.stack D.space.stack
      D.fixedInclusion D.action fix θ D.space.isDM.1 D.fixedStack_isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      D.theory.E D.theory.sourceDescent.descentIso desc.descentIso) :
    (D.changeGroupSquares ρ hρ fix θ).IsRestrictedDescent desc :=
  (ActionSquares.isRestrictedDescent_iff _ desc).mpr ((isChangeGroupDescent_iff ..).mp hd)

/-- A linearization of the differentials restricted along the change of groups is restricted along
its action squares. -/
theorem changeGroupSquares_isRestrictedDifferentials
    (ρ : (WTor).X ⟶ D.torus.val.X) (hρ : D.coordinateIsogeny = schemeStackMap ρ.left)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X
      D.space.toStackOver.X}
    (fix : Cell((groupSchemeActionProduct D.torus.val.X D.fixedStack).X, D.space.toStackOver.X;
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.fixedStack).vcomp D.fixedInclusion.left,
      (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X, D.space.toStackOver.X;
      aX, D.action.smul))
    (n : D.DifferentialsLinearization)
    (hn : RestrictsDifferentialsAlong D.fixedStack_isDM.1 D.space.isDM.1
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      D.fixedInclusion.left
      ((groupSchemeActionProductChangeGroup ρ D.fixedStack).vcomp
        (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      (groupSchemeActionProjectionPseudofunctor (WTor).X D.fixedStack) D.fixedAction.smul
      (changeGroupProjectionCell (G := WTor) (T := D.torus.val) ρ D.inclusion.stack D.space.stack
        D.fixedInclusion)
      (changeGroupActionCell (G := WTor) (T := D.torus.val) ρ D.inclusion.stack D.space.stack
        D.fixedInclusion fix θ)
      (groupSchemeActionProductChangeGroup ρ D.space.toStackOver)
      D.space.toStackOver.toBase (actFst (G := (WTor).X) D.space.toStackOver.toBase) n.lin) :
    (D.changeGroupSquares ρ hρ fix θ).IsRestrictedDifferentials n := by
  obtain ⟨b, ⟨bq⟩⟩ := exists_changeGroup_baseCell ρ D.space.toStackOver D.structureMap.onProduct
    D.structureMap.onProduct_fst
  exact (ActionSquares.isRestrictedDifferentials_iff _ n).mpr
    (hn.corresponds (groupSchemeActionProduct_isDeligneMumford D.torus.val _
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))) D.structureMap.onProduct b bq)

/-- Coherent cells along the change of groups, a restricted descent and a moving linearization of the
restricted differentials give the absolute localization term of the component. -/
theorem exists_absoluteTerm_of_changeGroupCells
    (ρ : (WTor).X ⟶ D.torus.val.X) (hρ : D.coordinateIsogeny = schemeStackMap ρ.left)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X
      D.space.toStackOver.X}
    (fix : Cell((groupSchemeActionProduct D.torus.val.X D.fixedStack).X, D.space.toStackOver.X;
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.fixedStack).vcomp D.fixedInclusion.left,
      (groupSchemeActionProductMap D.torus.val.X D.fixedInclusion).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X, D.space.toStackOver.X;
      aX, D.action.smul))
    (hC : HasChangeGroupCells (G := WTor) (T := D.torus.val) (F := D.inclusion.stack)
      (X := D.space.stack) ρ D.fixedInclusion D.action fix θ)
    (desc : D.RestrictedDescent) (hd : (D.changeGroupSquares ρ hρ fix θ).IsRestrictedDescent desc)
    (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
    (L : MovingLinearization r D.fixedStack_isDM.1
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      (dmConormalDifferential D.fixedStack_isDM.1 D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))) D.fixedInclusion.left
        D.space.toStackOver.toBase))
    (hL : (D.changeGroupSquares ρ hρ fix θ).IsRestrictedDifferentials L.linearization) :
    ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r D.inclusion.stack D.inclusion.isDM
      D.space.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      D.fixedInclusion D.theory.underlying.presentation D.theory.underlying.morphism desc
      (trivialEquivariantDMStack D.inclusion.stack D.inclusion.isDM r) x := by
  obtain ⟨hh, cu, c₀, c₁, c₂, Hp, Ha, Ep, Ea, H₀₁, H₀₂, H₂₁, E₀₁, E₀₂, E₂₁, C⟩ :=
    (hasChangeGroupCells_iff ..).mp hC
  exact D.exists_absoluteTerm_of_cells (D.changeGroupSquares ρ hρ fix θ) hh C desc hd hi
    L.linearization hL L.isQuasicoherent L.iso L.iso_comp

end HodgeAtoms.EquivariantFixedComponentData

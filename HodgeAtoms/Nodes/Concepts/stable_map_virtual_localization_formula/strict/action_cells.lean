module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell

/-!
# Coherent cells of the equivariant maps from stacks with trivial action

Let `act` be an action of `T` on `X` whose action map is compared with a coherent action by a
two-cell `θ`. An equivariant map from a stack `F` with trivial action, and a homomorphism
`ρ : G ⟶ T`, give a map of action groupoids. Its projection cell is an equality, and its action
cell is the fixing cell of the coherent action followed by `θ`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" T "," F ")" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

variable {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X) (F X : FppfSliceStack S)
  (i : StackOver.Hom (OnBase F) (OnBase X))

/-- The equality `pr ≫ i = ((ρ × 1) ≫ (1 × i)) ≫ pr` of the second projections, as a two-cell. -/
noncomputable abbrev changeGroupProjectionCell :
    Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
        (groupSchemeActionProductMap T.X i).left).vcomp
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase X))) :=
  eqc (congrArg (fun k => k.vcomp i.left)
      (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)).symm) ≪≫
    restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (groupSchemeActionProductChangeGroup ρ (OnBase F))
      (groupSchemeActionProductMap T.X i).left
      (eqc (groupSchemeActionProductMap_projections T.X i).2.symm)

/-- A comparison `fix` of the projection with an action map `aX`, restricted along `ρ` and followed
by a comparison `θ` of `aX` with another action map. The source has the trivial action of `G`. -/
noncomputable abbrev changeGroupActionCell
    {aX aS : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, aS)) :
    Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (trivialDmStackGroupAction G F).smul.vcomp i.left,
      ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
        (groupSchemeActionProductMap T.X i).left).vcomp aS) :=
  eqc (congrArg (fun k => k.vcomp i.left) ((trivialDmStackGroupAction_smul_eq_proj G F).trans
      (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)).symm)) ≪≫
    restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (groupSchemeActionProductChangeGroup ρ (OnBase F))
      (groupSchemeActionProductMap T.X i).left fix θ

/-- The map of action groupoids of an equivariant map `i` from a stack with trivial action, along
`ρ : G ⟶ T`, has coherent cells: there are cells for the unit sections and the three faces that
satisfy the unit law and the laws of the three faces. -/
def HasChangeGroupCells {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul)) : Prop :=
  ∃ hh cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁,
    CoherentActionCells (i := i.left) (hh := hh)
      (h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
        (groupSchemeActionProductMap T.X i).left)
      (uF := (trivialDmStackGroupAction G F).unitMap) (uX := act.unitMap)
      (d₀ := act.faceDrop) (d₁ := act.mulWhisker) (d₂ := act.assoc.vcomp act.actWhisker)
      (e₀ := (trivialDmStackGroupAction G F).faceDrop)
      (e₁ := (trivialDmStackGroupAction G F).mulWhisker)
      (e₂ := (trivialDmStackGroupAction G F).assoc.vcomp (trivialDmStackGroupAction G F).actWhisker)
      (changeGroupProjectionCell ρ F X i) (changeGroupActionCell ρ F X i fix θ)
      cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁

/-- The fixing cell of an equivariant map from a stack with trivial action: the comparison of the
projection with the coherent trivial action, then the equivariance cell. -/
noncomputable abbrev coherentFixingCell (T : Grp (Over S)) (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) :
    Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp
        (coherentActionUnderlyingMap T F (BaseAct(T,F)) X A α).left,
      (groupSchemeActionProductMap T.X
        (coherentActionUnderlyingMap T F (BaseAct(T,F)) X A α)).left.vcomp
          (coherentActionMorphism A).left) :=
  Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (trivialCoherentActionUnitCell T F)
      (coherentActionUnderlyingMap T F (BaseAct(T,F)) X A α).left ≪≫
    coherentActionMorphismCell (BaseAct(T,F)) A α
      (coherentActionUnderlyingMap T F (BaseAct(T,F)) X A α)
      (coherentActionUnderlyingMapComparison T F (BaseAct(T,F)) X A α)
      (coherentActionUnderlyingMapComparison_vertical T F (BaseAct(T,F)) X A α)

end HodgeAtoms

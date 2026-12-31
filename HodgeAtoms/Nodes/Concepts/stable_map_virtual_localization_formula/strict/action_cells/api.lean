module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
import all HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells

/-!
# The cells of an equivariant map from a stack with trivial action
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

variable {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X)

/-- The cells, equations and coherence laws which `HasChangeGroupCells` asserts. -/
theorem hasChangeGroupCells_iff {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul)) :
    HasChangeGroupCells ρ i act fix θ ↔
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
      cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ :=
  Iff.rfl

end HodgeAtoms

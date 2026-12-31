module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction

/-!
# Restriction of a descent along a change of groups

Let `ρ : G ⟶ T` be a homomorphism and `i : F ⟶ X` an equivariant map from a stack with trivial action.
If the resulting map of action groupoids has coherent cells, every descent of a complex on `X`
restricts to a descent on `F` for the trivial action of `G`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X) (F X : FppfSliceStack S)
  (i : StackOver.Hom (OnBase F) (OnBase X))
  (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul))
  (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
  (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
  (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
  (K : DerivedCategory (DifferentialStackModules (OnBase X).X))

/-- The isomorphism `δ'` between the two pullbacks of the restriction of `K` to `F` is the
restriction of the isomorphism `δ` along the change of groups. -/
def IsChangeGroupDescent
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) hX hTX).obj K ≅
      (dmStackDerivedPullback act.smul hX hTX).obj K)
    (δ' : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) hF hGF).obj
        ((dmStackDerivedPullback i.left hX hF).obj K) ≅
      (dmStackDerivedPullback (trivialDmStackGroupAction G F).smul hF hGF).obj
        ((dmStackDerivedPullback i.left hX hF).obj K)) : Prop :=
  δ' = fixedObstructionDescentIso i.left
    ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left)
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act.smul
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) (trivialDmStackGroupAction G F).smul
    (changeGroupProjectionCell ρ F X i) (changeGroupActionCell ρ F X i fix θ) hX hF hTX hGF K δ

/-- The defining equation of `IsChangeGroupDescent`. -/
theorem isChangeGroupDescent_iff {δ} {δ'} :
    IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF K δ δ' ↔
      δ' = fixedObstructionDescentIso i.left
        ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
          (groupSchemeActionProductMap T.X i).left)
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act.smul
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) (trivialDmStackGroupAction G F).smul
        (changeGroupProjectionCell ρ F X i) (changeGroupActionCell ρ F X i fix θ) hX hF hTX hGF K δ :=
  Iff.rfl

variable {ρ F X i act fix θ}

/-- With coherent cells, every descent on `X` restricts along the change of groups. -/
theorem HasChangeGroupCells.exists_descent (C : HasChangeGroupCells ρ i act fix θ)
    (hTTX : IsDeligneMumford (tripDom (G := T.X) (OnBase X).toBase))
    (hGGF : IsDeligneMumford (tripDom (G := G.X) (OnBase F).toBase))
    (L : EquivariantActionGroupoidDescent S T.X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _)) :
    ∃ desc : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i.left hX hF).obj K) hGF (smallEtaleHasDerivedCategory _)
        hGGF (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF K L.descentIso desc.descentIso := by
  obtain ⟨hh, cu, c₀, c₁, c₂, _, _, _, _, _, _, _, _, _, _, C⟩ :=
    (hasChangeGroupCells_iff ρ i act fix θ).mp C
  exact exists_restrictedDerivedDescent hF hX (trivialDmStackGroupAction G F) act hGF hTX hGGF hTTX
    i.left _ hh _ _ cu c₀ c₁ c₂ C K L

end HodgeAtoms

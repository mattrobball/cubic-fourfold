module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent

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

/-- Transport a change-of-groups comparison along an identification of the action
morphism and the two cells used to compare it with the strict action. -/
theorem changeGroupDescent_cells {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X) (F X : FppfSliceStack S)
  (i : StackOver.Hom (OnBase F) (OnBase X))
  (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul))
  {bX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix₂ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp bX))
  (θ₂ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; bX, act.smul))
  (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
  (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
  (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
  (K : DerivedCategory (DifferentialStackModules (OnBase X).X))
  {δ} {δ₂}
    (ea : aX = bX) (ef : HEq fix fix₂) (et : HEq θ θ₂)
    (hd : IsChangeGroupDescent (G := G) (T := T) ρ F X i act fix θ hX hF hTX hGF K δ δ₂) :
    IsChangeGroupDescent (G := G) (T := T) ρ F X i act fix₂ θ₂ hX hF hTX hGF K δ δ₂ := by
  subst bX
  cases eq_of_heq ef
  cases eq_of_heq et
  exact hd

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_differentials
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differentials_along
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.change_group_base_cell
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api

/-!
# Restricted differentials along a change of groups
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Base[" S "]" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "Pr[" G ", " X "]" => groupSchemeActionProjectionPseudofunctor (Grp.X G) (OnBase X)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The map of action products of a map of stacks and of groups lies over the map of groups. -/
theorem actionProductMap_changeGroup_fst {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X)
    {F X : StackOver S} (i : StackOver.Hom F X) :
    ((groupSchemeActionProductMap G.X i).left.vcomp (groupSchemeActionProductChangeGroup ρ X)).vcomp
        (actFst (G := T.X) X.toBase) =
      (actFst (G := G.X) F.toBase).vcomp (schemeStackMap ρ.left) := by
  let j := (groupSchemeActionProductMap G.X i).left
  let q := groupSchemeActionProductChangeGroup ρ X
  calc (j.vcomp q).vcomp (actFst (G := T.X) X.toBase)
      = j.vcomp (q.vcomp (actFst (G := T.X) X.toBase)) := (vcomp_assoc_schemeStack j q _).symm
    _ = j.vcomp ((actFst (G := G.X) X.toBase).vcomp (schemeStackMap ρ.left)) :=
      congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X
        (schemeStack T.X.left) => j.vcomp z) (groupSchemeActionProductChangeGroup_fst ρ X)
    _ = (j.vcomp (actFst (G := G.X) X.toBase)).vcomp (schemeStackMap ρ.left) :=
      vcomp_assoc_schemeStack j _ _
    _ = _ := congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct G.X F).X
        (schemeStack G.X.left) => z.vcomp (schemeStackMap ρ.left))
        (groupSchemeActionProductMap_left_fst G.X i)

/-- An isomorphism of pullbacks of restricted differentials which corresponds to the pullback of
functions along the projection and the action of `G`, where `G` acts through a map `ρ` to `T`, corresponds
to the pullback of functions along the projection and the action of `T`. -/
theorem RestrictsDifferentials.exists_corresponds_changeGroup {S : Scheme.{u}} {G T : Grp (Over S)}
    (ρ : G.X ⟶ T.X) (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (hTB : IsDeligneMumford (groupSchemeActionProduct T.X Base[S]).X)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hact : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase)
    (smul : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X)
    (ηa : Cell((groupSchemeActionProduct G.X (OnBase X)).X, (OnBase X).X;
      act, (groupSchemeActionProductChangeGroup ρ (OnBase X)).vcomp smul))
    {s : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X (OnBase F).X}
    (hs : s = Pr[G, F])
    (before₂ : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (Pr[G, F]).vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp Pr[G, X]))
    (after₂ : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (Pr[G, F]).vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp act))
    (cart : IsTwoCartesian Pr[G, X] (actFst (G := G.X) (OnBase X).toBase) (OnBase X).toBase
      (groupToBase (G := G.X)))
    (m : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X
      (groupSchemeActionProduct T.X Base[S]).X)
    (hm : m.vcomp (actFst (G := T.X) (𝟙 (schemeStack S).toSchPseudofunctor)) =
      actFst (G := T.X) (OnBase X).toBase)
    {l : (dmModulePullback Pr[G, F] hF hGF).obj
          ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)) ≅
        (dmModulePullback s hF hGF).obj
          ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase))}
    (H : RestrictsDifferentials hF hX hGF hGX i.left (groupSchemeActionProductMap G.X i).left Pr[G, X]
      act Pr[G, F] Pr[G, F] before₂ after₂ (OnBase X).toBase (actFst (G := G.X) (OnBase X).toBase) l) :
    ∃ (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X
          (groupSchemeActionProduct T.X (OnBase X)).X)
      (_ : h.vcomp (actFst (G := T.X) (OnBase X).toBase) =
        (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left))
      (before : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
        (Pr[G, F]).vcomp i.left, h.vcomp Pr[T, X]))
      (after : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
        s.vcomp i.left, h.vcomp smul)),
      CorrespondsOnDifferentials hF hX hGF hTX hTB i.left h Pr[T, X] smul Pr[G, F] s before after
        (OnBase X).toBase m l.hom := by
  obtain ⟨before, after, HH⟩ := RestrictsDifferentials.exists_along hF hX hGF hTX hGX i.left
    (groupSchemeActionProductMap G.X i).left (groupSchemeActionProductChangeGroup ρ (OnBase X))
    Pr[T, X] smul Pr[G, X] act hs before₂ after₂ ηa (OnBase X).toBase
    (actFst (G := G.X) (OnBase X).toBase) (groupToBase (G := G.X))
    (actionProductBaseCell G X Pr[G, X] rfl) (actionProductBaseCell G X act hact)
    (groupSchemeActionProductChangeGroup_snd ρ (OnBase X)).symm cart H
  obtain ⟨b, ⟨bq⟩⟩ := exists_changeGroup_baseCell ρ (OnBase X) m hm
  exact ⟨_, actionProductMap_changeGroup_fst ρ i, before, after, HH.corresponds hTB m b bq⟩

end HodgeAtoms

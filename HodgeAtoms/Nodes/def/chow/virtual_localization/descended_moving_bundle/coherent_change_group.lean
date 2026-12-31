module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differentials_change_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_differentials
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.coherent_conormal_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api

/-!
# The linearization of the restricted differentials and a map of groups

Let a split torus act on a stack through a map to a group. The linearization of the restricted
differentials in coherent conormal data corresponds to the pullback of functions along the projection and
the action of that group.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let a split torus `G` act on `X` through a map `ρ` to `T`, and let `i : F ⟶ X` be equivariant with trivial
action on `F`. The linearization of the restricted differentials in coherent conormal data corresponds
to the pullback of functions along the projection and the action of `T`. -/
theorem IsCoherentFixedConormal.exists_corresponds_changeGroup (r : ℕ) {S : Scheme.{u}} {T : Grp (Over S)}
    (ρ : (splitTorusOver S (ULift.{u} (Fin r))).X ⟶ T.X) {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) X.val)
    (α : (Triv[(splitTorusOver S (ULift.{u} (Fin r))), F]).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (Triv[(splitTorusOver S (ULift.{u} (Fin r))), F]).restrict ▸ A.restrict ▸
          (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X)
    (hTrip : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hTB : IsDeligneMumford (groupSchemeActionProduct T.X (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).X)
    (smul : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X)
    (ηa : Cell((groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left, (groupSchemeActionProductChangeGroup ρ (OnBase X)).vcomp smul))
    (m : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (groupSchemeActionProduct T.X (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).X)
    (hm : m.vcomp (actFst (G := T.X) (𝟙 (schemeStack S).toSchPseudofunctor)) =
      actFst (G := T.X) (OnBase X).toBase)
    {C : DifferentialStackModules (OnBase F).X}
    (d : C ⟶ (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase))
    (c : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hTrip C)
    (l : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hTrip
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (hD : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hTrip ⟨_, _, d, c, l⟩) :
    ∃ (h : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X
          (groupSchemeActionProduct T.X (OnBase X)).X)
      (_ : h.vcomp (actFst (G := T.X) (OnBase X).toBase) =
        (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left))
      (before : Cell((groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X, (OnBase X).X;
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).vcomp i.left,
        h.vcomp (groupSchemeActionProjectionPseudofunctor T.X (OnBase X))))
      (after : Cell((groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X, (OnBase X).X;
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F).smul.vcomp i.left, h.vcomp smul)),
      CorrespondsOnDifferentials hF hX hGF hTX hTB i.left h
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) smul
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)) (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F).smul
        before after (OnBase X).toBase m l.lin.hom := by
  have H := IsCoherentFixedConormal.restrictsDifferentials r A α i e vertical hF hX hGF hGX hTrip _ hD
  exact H.2.exists_corresponds_changeGroup ρ F X i hF hX hGF hTX hGX hTB _
    (Over.w (coherentActionMorphism A)) smul ηa (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) F) _ _ H.1 m hm

end HodgeAtoms

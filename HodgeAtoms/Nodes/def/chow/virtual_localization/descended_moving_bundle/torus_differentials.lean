module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.coordinateIsogeny
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.coherent_change_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.torus_action_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api

/-!
# The linearization of the restricted differentials and the original torus

The linearization of the restricted differentials in coherent conormal data corresponds to the pullback
of functions along the projection and the action of the original torus.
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
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The linearization of the restricted differentials given by the action of the split torus of rank
one corresponds to the pullback of functions along the projection and the action of the original
torus, for a pair of cells over the coordinate isogeny. -/
theorem TorusObstructionFixedData.exists_correspondsOnDifferentials {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    let F := D.inclusion.stack
    let hF := D.inclusion.isDM.1
    let hX := D.space.isDM.1
    let hTF := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF
    let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver hX
    let p := groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver
    let p' := groupSchemeActionProjectionPseudofunctor (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase F)
    let a' := (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F).smul
    let i : StackOver.Hom (OnBase F) (OnBase D.space.stack) := D.underlyingInclusion
    let A := D.ambient.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
    let α := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F D.space.stack D.ambient.action
      D.inclusion.equivariant
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison D.space.stack.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ D.space.stack.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
      (vertical : ∀ z, (CoGrothendieck.forget D.space.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
      (c : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hTF
        (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
        (dmConormalModule i.left hX hF))
      (l : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hTF
        (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
        ((dmModulePullback D.underlyingInclusion.left hX hF).obj
          (dmBaseDifferentials hX D.space.toStackOver.toBase)))
      (_ : IsCoherentFixedConormal A α i e vertical hF hX hTF
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase D.space.stack) hX)
        (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
        ⟨_, _, dmConormalDifferential hF hX (schemeStack_isDeligneMumford Pt[k]) i.left
          (OnBase D.space.stack).toBase, c, l⟩),
      ∃ (m : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase F)).X
          (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X)
        (_ : m.vcomp (actFst (G := D.torus.val.X) D.space.toStackOver.toBase) =
          (actFst (G := (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X) (OnBase F).toBase).vcomp D.coordinateIsogeny)
        (before : Cell((groupSchemeActionProduct (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase F)).X, D.space.toStackOver.X;
          p'.vcomp D.underlyingInclusion.left, m.vcomp p))
        (after : Cell((groupSchemeActionProduct (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase F)).X, D.space.toStackOver.X;
          a'.vcomp D.underlyingInclusion.left, m.vcomp D.action.smul)),
        CorrespondsOnDifferentials hF hX hTF hTX
          (groupSchemeActionProduct_isDeligneMumford D.torus.val Base[k]
            (schemeStack_isDeligneMumford Pt[k]))
          D.underlyingInclusion.left m p D.action.smul p' a' before after
          D.space.toStackOver.toBase D.structureMap.onProduct l.lin.hom := by
  intro F hF hX hTF hTX p p' a' i A α e vertical c l hD
  refine D.nonempty_actionMapCell.elim fun ηa => ?_
  have h := IsCoherentFixedConormal.exists_corresponds_changeGroup 1
    (S := Pt[k]) (T := D.torus.val) (F := F) (X := D.space.stack)
    ((splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom ≫ D.isogeny).hom.hom A α i e vertical hF hX hTF
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase D.space.stack) hX)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
    hTX (groupSchemeActionProduct_isDeligneMumford D.torus.val Base[k]
      (schemeStack_isDeligneMumford Pt[k])) D.action.smul ηa
    D.structureMap.onProduct D.structureMap.onProduct_fst
    (C := dmConormalModule i.left hX hF)
    (dmConormalDifferential hF hX (schemeStack_isDeligneMumford Pt[k]) i.left
      (OnBase D.space.stack).toBase) c l hD
  exact h.elim fun m hm => hm.elim fun he hs => ⟨m,
    he.trans (congrArg (fun z => (actFst (G := (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X)
      (OnBase F).toBase).vcomp z) D.coordinateIsogeny_eq.symm), hs⟩

end HodgeAtoms

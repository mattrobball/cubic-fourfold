module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.moving_predicate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.surjection_underlying

/-!
# The equivariant surjection onto the conormal module
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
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

attribute [local implicit_reducible] StackOver.toOver EquivariantDMStack.restrictGroup
attribute [local irreducible] sliceExtensionTotalComparison
seal DerivedCategory.Q

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
/-- The degree-zero bundle of a moving resolution maps onto the conormal module of the fixed stack.
The map is equivariant for the linearization of the conormal module given by the action, and followed
by the conormal differential it is the differential of the resolution. -/
theorem exists_equivariantConormalSurjection {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D) :
    let F := D.inclusion.stack
    let X := D.space.stack
    let hF := D.inclusion.isDM.1
    let hX := D.space.isDM.1
    let hGF := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF
    let hGX := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X) hX
    let hGGF := groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF
    let A := D.ambient.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
    let α := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X D.ambient.action D.inclusion.equivariant
    let i : StackOver.Hom (OnBase F) (OnBase X) :=
      trivialActionUnderlyingMap F D.ambient D.inclusion.equivariant
    let d := dmConormalDifferential hF hX (schemeStack_isDeligneMumford Pt[k]) i.left
      (OnBase X).toBase
    ∃ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
      (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
      (c : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF hGGF
        (dmConormalModule i.left hX hF))
      (l : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
      (q : R.moving.bundles.complex.X 0 ⟶ dmConormalModule i.left hX hF),
      IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF ⟨_, _, d, c, l⟩ ∧ Epi q ∧
        IsEquivariantModuleHom 1 F hF (R.moving.bundles.lin 0) c q ∧
        q ≫ d = descendedMovingDifferential R := by
  let cond : ∀ i : StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack),
      ((R.moving.bundles.complex.X 0 ⟶ (dmModulePullback i.left D.space.isDM.1
        D.inclusion.isDM.1).obj (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)) →
        Prop) → Prop := fun j P =>
      let F := D.inclusion.stack
      let X := D.space.stack
      let hF := D.inclusion.isDM.1
      let hX := D.space.isDM.1
      let hGF := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF
      let hGX := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X) hX
      let hGGF := groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF
      let A := D.ambient.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
      let α := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X D.ambient.action D.inclusion.equivariant
      let i : StackOver.Hom (OnBase F) (OnBase X) := j
      let d := dmConormalDifferential hF hX (schemeStack_isDeligneMumford Pt[k]) i.left
        (OnBase X).toBase
      ∃ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
          sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
            (show F.val ⟶ X.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
              (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
        (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
        (c : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF hGGF
          (dmConormalModule i.left hX hF))
        (l : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF hGGF
          ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
        (q : R.moving.bundles.complex.X 0 ⟶ dmConormalModule i.left hX hF),
        IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF ⟨_, _, d, c, l⟩ ∧ Epi q ∧
          IsEquivariantModuleHom 1 F hF (R.moving.bundles.lin 0) c q ∧
          P (q ≫ d)
  have h := exists_equivariantConormalSurjection_underlying R
  set_option backward.isDefEq.respectTransparency true in
  with_reducible_and_instances
    have tr := movingDifferentialPredicate R cond
    dsimp only [cond] at h tr ⊢
    exact tr h
end HodgeAtoms

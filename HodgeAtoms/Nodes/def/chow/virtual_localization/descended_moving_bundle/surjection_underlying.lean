module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.coherent_linearizations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restrict_group_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_moving
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_differentials_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.torus_differentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.slice_surjection

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differentials_descend
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api

/-!
# The equivariant surjection onto the conormal module, along the underlying inclusion
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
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

attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison
attribute [local implicit_reducible] StackOver.toOver
seal DerivedCategory.Q in
/-- The degree-zero bundle of a moving resolution maps equivariantly onto the conormal module of the
underlying inclusion; followed by the conormal differential, the map is the one to the restricted
differentials. -/
theorem exists_equivariantConormalSurjection_underlying {k : Type u} [Field k]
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
    let i : StackOver.Hom (OnBase F) (OnBase X) := D.underlyingInclusion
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
        DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (q ≫ d)) =
          R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentials := by
  intro F X hF hX hGF hGX hGGF A α i d
  let base := Base[k]
  set_option backward.isDefEq.respectTransparency true in
  with_implicit
    have key := @movingSurjectionOfSliceRestriction.{u} k _ D.inclusion.stack D.inclusion.isDM
      D.restrictedComplex R.moving D.torus D.space
      D.space.isDM.1 D.space.isDM.2.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct D.torus.val.X base).X
      (groupSchemeActionProduct_isDeligneMumford D.torus.val base (schemeStack_isDeligneMumford Pt[k]))
      D.structureMap.onProduct D.action.smul D.theory.E _ D.theory.descent.descentIso
      D.differentialsDescend D.underlyingInclusion D.coordinateIsogeny
      (MovingTwoTermPresentation.restrictedDescentIso D R.moving)
      R.descent_restricted D.restrictedComplex_spec
      (MovingTwoTermPresentation.restrictedDescentIso_eq D R.moving)
    have key₀ := @key D.restrictedToDifferentials D.isIso_homology_restrictedToDifferentials
      D.restrictedToDifferentials_eq
  have hi' : i = coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]) X D.ambient.action
      D.inclusion.equivariant := D.underlyingInclusion_spec
  have hi : Stack.IsClosedImmersion i.left := hi' ▸ D.inclusion.closed
  refine (exists_restrictGroup_comparison (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X D.ambient.action
    D.inclusion.equivariant i hi').elim fun e v => ?_
  have hm : (coherentFixedConormalDifferential A α i e v hi hF hX hGF hGX hGGF).IsMoving 1 := by
    have key : ∀ (i₁ : StackOver.Hom (OnBase F) (OnBase X))
        (_ : i₁ = coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]) X D.ambient.action
          D.inclusion.equivariant) (h₁ : Stack.IsClosedImmersion i₁.left)
        (e₁ : CoGrothendieck.map i₁.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
        (v₁ : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e₁.hom.app z)),
        (coherentFixedConormalDifferential A α i₁ e₁ v₁ h₁ hF hX hGF hGX hGGF).IsMoving 1 := by
      rintro _ rfl h₁ e₁ v₁
      exact D.coherentConormal_isMoving e₁ v₁
    exact key i hi' hi e v
  refine (exists_coherentConormal_linearizations 1 (F := D.inclusion.stack) (X := D.space.stack) A α D.underlyingInclusion e v hi D.inclusion.isDM.1 D.space.isDM.1 hGF hGX hGGF hm).elim
    fun c h => h.elim fun l h => h.elim fun hc h => h.elim fun hd h =>
      h.elim fun qc h => h.elim fun w hw => ?_
  have hwit := D.exists_correspondsOnDifferentials e v c l hc
  set_option backward.isDefEq.respectTransparency true in
  with_implicit
    have surj := @key₀ (dmConormalModule D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1)
      c l qc d w hw hd hwit
    refine surj.elim fun q h => ?_
  exact ⟨e, v, c, l, q, hc, h⟩

end HodgeAtoms

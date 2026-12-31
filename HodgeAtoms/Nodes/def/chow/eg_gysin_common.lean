module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.commonMixedMap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.transported
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.mixed_gysin.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.def.chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.def.stack_layer.flat_stack_hom_descent
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.egCommonRegular"]
theorem egCommonRegular {Y' Y C' C : StackOver S}
    (hC : IsSeparatedDMFiniteType C)
    (j : StackOver.Hom Y' Y) (J : StackOver.Hom C' C)
    (v : StackOver.Hom C Y) (v' : StackOver.Hom C' Y')
    {d : ℕ} (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v.left)
    (hsq : IsTwoCartesian v'.left J.left j.left v.left) :
    IsStackRegularClosedImmersionOfCodimension d J.left := by
  have hc : IsClosedImmersion J.left :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq)
      ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp hj).1
  obtain ⟨a⟩ := hC.1.isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨U,l,b,hl,hlc⟩ := exists_scheme_closed_chart J.left hc a.map
  have : AlgebraicGeometry.IsClosedImmersion l := hl
  have hreg := isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth hj
    (a.map.vcomp v.left) (compositionRepresentableSmooth _ _ a.isSmooth hv)
    l (b.vcomp v'.left) (isTwoCartesian_paste_left hsq hlc rfl rfl)
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square a l b hlc
    ((Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion).mp hreg)
    (fun t => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hC.2.2 t)

set_option quotPrecheck false
local notation "quot(" X ")" => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "mix(" X "," Y "," f "," a ")" =>
  stackActionMixedQuotientMapAlong Tgrp (X).stack (X).action (a).classifying (Y).stack (Y).action f

theorem egCommonFacts (X : AffineEquivariantDMStack k r) {i c : ℤ}
    (a b : EdidinGrahamStablePair (K := k) r i c) :
    IsSeparatedDMFiniteType (a.common b quot(X)) ∧
    IsFlatMorphismDMStacks (a.commonFst b quot(X)).left ∧
    IsPureRelativeDimensionDMStacks (a.commonFst b quot(X)).left b.pair.dimension ∧
    IsFlatMorphismDMStacks (a.commonSnd b quot(X)).left ∧
    IsPureRelativeDimensionDMStacks (a.commonSnd b quot(X)).left a.pair.dimension ∧
    IsRepresentableWith (HoldsViaSome @Smooth) (a.commonFst b quot(X)).left := by
  let t := X.toStackOver.chowDimension + 1
  let h := X.comparisons t
  let A : EdidinGrahamStablePair (K := k) r t X.toStackOver.chowDimension :=
    ⟨a.codim, by dsimp [t]; omega, a.pair, a.classifying, a.classifies⟩
  let B : EdidinGrahamStablePair (K := k) r t X.toStackOver.chowDimension :=
    ⟨b.codim, by dsimp [t]; omega, b.pair, b.classifying, b.classifies⟩
  refine ⟨h.comparisonDM A B, h.fstFlat A B, h.fstDim A B, h.sndFlat A B, h.sndDim A B, ?_⟩
  exact twoFiberProductFst_isRepresentableWith_gen (a.toQuotient quot(X)).left
    (b.toQuotient quot(X)).left (a.mixed quot(X)).X.isGroupoid (b.mixed quot(X)).X.isGroupoid
    (b.toQuotient_isRepresentableWith_smooth quot(X))

theorem egCommonMapSquares (X Y : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action) {i c : ℤ}
    (a b : EdidinGrahamStablePair (K := k) r i c) :
    ∃ L : StackOver.Hom (a.common b quot(X)) (a.common b quot(Y)),
      IsTwoCartesian (a.commonFst b quot(X)).left L.left (mix(X,Y,f,a)).left
        (a.commonFst b quot(Y)).left ∧
      IsTwoCartesian (a.commonSnd b quot(X)).left L.left (mix(X,Y,f,b)).left
        (a.commonSnd b quot(Y)).left := by
  obtain ⟨ca, hca⟩ := (mixedQuotientMap_isTwoCartesian X Y f a).exists_lift_isEquivalence
  obtain ⟨cb, hcb⟩ := (mixedQuotientMap_isTwoCartesian X Y f b).exists_lift_isEquivalence
  obtain ⟨L,s,t,-,-,hs,ht,-⟩ := exists_commonMixedMap
    (a.toQuotient quot(X)) (b.toQuotient quot(X))
    (a.toQuotient quot(Y)) (b.toQuotient quot(Y))
    (equivariantQuotientMap X Y f) mix(X,Y,f,a) mix(X,Y,f,b) ca cb hca hcb
  exact ⟨L, isTwoCartesian_of_lift_isEquivalence (a.commonFst b quot(X)).left L.left (mix(X,Y,f,a)).left (a.commonFst b quot(Y)).left s hs,
    isTwoCartesian_of_lift_isEquivalence (a.commonSnd b quot(X)).left L.left (mix(X,Y,f,b)).left (a.commonSnd b quot(Y)).left t ht⟩
end HodgeAtoms.Stack

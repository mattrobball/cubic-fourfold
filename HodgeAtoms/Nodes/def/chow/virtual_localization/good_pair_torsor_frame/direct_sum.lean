module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent

import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.detect
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.functoriality
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_coord
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.fixed_base.api
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "bMap" X:max => (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction
local notation "und(" f ")" => (coherentActionUnderlyingMap Tgrp _ _ _ _ f).left
local notation "Desc(" Y ", " act ", " K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tgrp) (Y).isDM.1 act K
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
/-- `δ'` is the restriction of `δ` along the equivariant map `f` from `Y` to `Z`. -/
local notation "Restr(" f "; " Z ", " Y "; " actZ ", " actY "; " K "; " δ ", " δ' ")" =>
  IsRestrictedActionGroupoidIso und(f)
    (schemeStackMap (𝟙 Tgrp : Tgrp ⟶ Tgrp).hom.hom.left)
    (actFst (G := Grp.X Tgrp) (Z).toStackOver.toBase) (actFst (G := Grp.X Tgrp) (Y).toStackOver.toBase)
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Z).toStackOver) (actZ).smul
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Y).toStackOver) (actY).smul
    (Z).isDM.1 (Y).isDM.1
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Z).toStackOver (Z).isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1) K
    (EquivariantActionGroupoidDescent.descentIso δ) (EquivariantActionGroupoidDescent.descentIso δ')

/-- Let three arrows on the mixed space of `Y` be the descents of equivariant arrows `φ₁`, `φ₂` and
`φ` along one frame. An equivariant decomposition of the source of `φ` into those of `φ₁` and `φ₂`,
compatible with the arrows, descends to a decomposition on the mixed space. -/
theorem GoodPairTorsorFrame.exists_biprod_iso {Y : AffineEquivariantDMStack k r}
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    {v d : ℤ} {a : EdidinGrahamStablePair (K := k) r v d} (𝔣 : GoodPairTorsorFrame Y act a)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap Y)).X (a.mixed (bMap Y)).X}
    (hB : IsAlgebraicStack (a.mixed (bMap Y)).X) (CM : RelativeDmCotangentPresentation f)
    {N₁ N₂ N : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X)}
    (ν₁ : N₁ ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB))
    (ν₂ : N₂ ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB))
    (ν : N ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB))
    (C : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    {K₁ K₂ K : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    (φ₁ : K₁ ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (φ₂ : K₂ ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (δ₁ : Desc(Y, act, K₁)) (δ₂ : Desc(Y, act, K₂)) (δ : Desc(Y, act, K))
    (h₁ : 𝔣.Descends hM hB CM ν₁ C φ₁ δ₁) (h₂ : 𝔣.Descends hM hB CM ν₂ C φ₂ δ₂)
    (h : 𝔣.Descends hM hB CM ν C φ δ)
    (i₁ : K₁ ⟶ K) (i₂ : K₂ ⟶ K) (hi : IsIso (biprod.desc i₁ i₂))
    (e₁ : IsEquivariantDerivedHom Y.isDM.1 act δ₁ δ i₁)
    (e₂ : IsEquivariantDerivedHom Y.isDM.1 act δ₂ δ i₂)
    (hφ₁ : i₁ ≫ φ = φ₁) (hφ₂ : i₂ ≫ φ = φ₂)
    (hN₁ : IsDmSmallQcoh hM N₁) (hN₂ : IsDmSmallQcoh hM N₂) (hN : IsDmSmallQcoh hM N) :
    ∃ σ : N₁ ⊞ N₂ ≅ N, σ.hom ≫ ν = biprod.desc ν₁ ν₂ := by
  obtain ⟨b, hb, c, C', hM', _, j, hj, eq⟩ := (𝔣.descends_iff hM hB CM ν C φ δ).mp h
  obtain ⟨j₁, hj₁, eq₁⟩ := 𝔣.descends_with_fixed_base hM hB CM ν₁ C φ₁ δ₁ h₁ b hb c C'
  obtain ⟨j₂, hj₂, eq₂⟩ := 𝔣.descends_with_fixed_base hM hB CM ν₂ C φ₂ δ₂ h₂ b hb c C'
  let t := (a.principalProjection (qMap Y)).left
  let L := dmStackDerivedPullback t hM 𝔣.isDM
  let G := dmStackDerivedPullback 𝔣.p Y.isDM.1 𝔣.isDM
  have addL : L.Additive := dmStackDerivedPullback_additive _ _ _
  have addG : G.Additive := dmStackDerivedPullback_additive _ _ _
  have dsc := fun A => goodPairPrincipalProjection_descendHom a (qMap Y) 𝔣.isDM hM A N hN
  obtain ⟨f₁, hf₁⟩ := ((dsc N₁).2 _).mpr
    (dmMarkedHomKernelPair (X := Y.toStackOver) t 𝔣.p 𝔣.isDM hM 𝔣.overlap j₁ j hj₁ hj i₁ e₁)
  obtain ⟨f₂, hf₂⟩ := ((dsc N₂).2 _).mpr
    (dmMarkedHomKernelPair (X := Y.toStackOver) t 𝔣.p 𝔣.isDM hM 𝔣.overlap j₂ j hj₂ hj i₂ e₂)
  let σ := biprod.desc f₁ f₂
  have hs : IsIso (L.map σ) := isIso_of_marked_biprod L G i₁ i₂ hi j₁ j₂ j f₁ f₂ hf₁ hf₂
  obtain ⟨e, he⟩ := goodPairPrincipalProjection_descendIso a (qMap Y) 𝔣.isDM hM _ N
    (isDmSmallQcoh_biprod hM hN₁ hN₂) hN (asIso (L.map σ))
    (((dsc _).2 (L.map σ)).mp ⟨σ, rfl⟩)
  have es : e.hom = σ := (dsc _).1 he
  refine ⟨e, ?_⟩
  rw [es]
  let u : StackInGroupoids.Hom (a.principalCover (qMap Y)).X (schemeStack a.pair.torsorObject.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left
      (schemeStackMap a.pair.torsorObject.π.left)
  let Mcot := (RelativeDmCotangentDescent hM 𝔣.isDM hB
    (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack
    f u t b c CM C').val
  have hm : IsIso Mcot := hM'
  let tr := (DerivedCategory.TStructure.t (C := DifferentialStackModules
    (a.principalCover (qMap Y)).X)).truncGE (-1)
  have detect := fun A => goodPairPrincipalProjection_truncated_injective a (qMap Y) 𝔣.isDM hM A _
    (isDmSmallQcoh_truncatedCotangent hM hB CM (-1))
  dsimp only [σ]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc]
    apply detect N₁
    dsimp only
    rw [← cancel_mono (tr.map Mcot), eq₁, dmTruncatedPullback_comp_left, hf₁,
      Category.assoc, eq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← hφ₁, dmTruncatedPullback_comp_left, Category.assoc]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc]
    apply detect N₂
    dsimp only
    rw [← cancel_mono (tr.map Mcot), eq₂, dmTruncatedPullback_comp_left, hf₂,
      Category.assoc, eq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← hφ₂, dmTruncatedPullback_comp_left, Category.assoc]

end HodgeAtoms

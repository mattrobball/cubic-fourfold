module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.graph_vanishing
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.scheme_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.rank
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_cover_degree
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- The Chern character of a bundle which comes from a smooth projective variety `F` along a map over
the complex numbers vanishes above the dimension of `F`. -/
theorem qrrFlowGRRCharacterTotal_eq_zero (F : SmoothProjectiveComplexVariety)
    {Z : StackOver (Spec (CommRingCat.of ℂ))} (hZ : IsSeparatedDMFiniteType Z)
    (f : Z.X.toSchPseudofunctor ⟶ (schemeStack F.scheme).toSchPseudofunctor)
    (hover : Nonempty ((f ≫ schemeStackMap F.over.hom : Z.X.toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor) ≅ Z.toBase))
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (G : StackFiniteLocallyFreeModule Z.X) (r : ℕ) (hG : ∀ x t, (G.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale G ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f E))) (l : ℕ)
    (hl : TopologicalSpace.dim F.over.left < l) : qrrFlowGRRCharacterTotal hZ G r hG l = 0 := by
  by_cases gp : Nonempty (GeometricPoint Z.X)
  swap
  · haveI := stackPoints_isEmpty_of_not_nonempty_geometricPoint Z.X gp
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    haveI := rationalChowGroup_subsingleton_of_isEmpty Z.X m
    rw [Subsingleton.elim γ 0, map_zero, map_zero]
  obtain ⟨E', hE', e'⟩ := qrrCharacterDimension_existsConstRank F hZ f E G r hG e gp.some
  rw [qrrFlowGRRCharacterTotal_congr hZ G _ r hG (stackFiniteLocallyFree_pullback_rank f E' r hE') e' l]
  refine DirectSum.linearMap_ext ℚ fun m => ?_
  refine rationalChowGroup_linearMap_ext hZ m _ _ fun W => ?_
  obtain ⟨T, hTint, hT, p, hp, u, hu, -, WT, hWT, hWTdim, a, ha, hpush⟩ :=
    segreZero_gen_cover_degree Z hZ m W.2.2 W
  haveI : IsSeparated T.hom := hp.2.2.2.1
  haveI : LocallyOfFiniteType T.hom := hp.2.2.2.2.1
  haveI : QuasiCompact T.hom := hp.2.2.2.2.2.1
  haveI := pureRelativeDimension_of_whole_substack T WT hWT m.toNat hWTdim
  -- the underlying map of schemes, over the complex numbers
  let ut : (schemeStack T.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := u.left
  obtain ⟨g, hg⟩ : ∃ g : T.left ⟶ F.over.left, ut ≫ f = schemeStackMap g :=
    ⟨_, delta_flat_strongTrans_eq_schemeStackMap (Z := F.over.left) (ut ≫ f)⟩
  have hgC : g ≫ F.over.hom = T.hom := by
    obtain ⟨o⟩ := hover
    let c : (schemeStack F.over.left).toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor := schemeStackMap F.over.hom
    have h₁ : (schemeStackMap (g ≫ F.over.hom) : (schemeStack T.left).toSchPseudofunctor ⟶ _) =
        (ut ≫ f) ≫ c := by
      rw [hg]
      exact schemeStackMap_comp_eq g F.over.hom
    have h₂ : ut ≫ Z.toBase = schemeStackMap T.hom := Over.w u
    have h := preimage_homOfStrongTrans_eq_of_iso
      (eqToIso h₁ ≪≫ α_ ut f c ≪≫ Bicategory.whiskerLeftIso ut o ≪≫ eqToIso h₂)
    have hs : ∀ v : T.left ⟶ Spec (CommRingCat.of ℂ),
        yoneda.preimage (homOfStrongTrans (schemeStackMap v)) = v := fun v => yoneda.preimage_map v
    exact (hs _).symm.trans (h.trans (hs _))
  have hbundle : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback u.left
      (stackFiniteLocallyFree_pullback f E')) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (schemeStackMap g) E')) :=
    qrrFlowGRRBundle_comp hT.1 hZ.1 (schemeStack_isDeligneMumford F.scheme) u.left f _
      ⟨eqToIso hg⟩ E'
  have hWTtop : WT.W = ClosedSubstack.top (schemeOverStack T).X := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    rw [hWT, ClosedSubstack.top_objects_prop]
  have hm : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg W.2.2
  have hzero := qrrFlowGRRCharacter_scheme_eq_zero F T m.toNat g hgC hT E' r hE' _
    (stackFiniteLocallyFree_pullback_rank u.left _ r (stackFiniteLocallyFree_pullback_rank f E' r hE'))
    hbundle l hl
  rw [hm, ← hWTtop, closedSubstackFundamentalChowClass_eq_quotient_single hT WT m ⟨hWTdim, W.2.2⟩]
    at hzero
  have h := qrrFlowGRRPush_character hT hZ u hu (stackFiniteLocallyFree_pullback f E') r
    (stackFiniteLocallyFree_pullback_rank f E' r hE') l
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack T).X d) m
      ((rationalChowQuotientComparison (schemeOverStack T) hT m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨WT, hWTdim, W.2.2⟩ (1 : ℚ)))))
  rw [hzero, map_zero, qrrFlowGRRPush_lof, hpush, map_smul, map_smul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left ha.ne'

end HodgeAtoms

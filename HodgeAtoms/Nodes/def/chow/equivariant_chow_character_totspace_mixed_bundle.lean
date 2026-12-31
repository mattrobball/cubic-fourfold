module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.section_stack_equivalences
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_section_iso
import HodgeAtoms.Nodes.«def».chow.torus_character_line.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.bundle_section_sheaf_pullback

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))

/-- The mixed space of the character total space over `X` is the total space of the character
line pulled back to the mixed space of `X`, with the mixed maps of the projection and the zero
section corresponding to the bundle projection and the zero section. -/
theorem exists_mixedQuotient_characterTotSpace_bundle
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    {C : StackOver (Spec (CommRingCat.of k))} (c : StackOver.Hom C BT) :
    let L := equivariantChowCharacterTotSpace X χ
    let MX := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp X.stack X.action) c
    let ML := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp L.stack L.action) c
    let mP : StackOver.Hom ML MX := stackActionMixedQuotientMapAlong Tgrp L.stack L.action c
      X.stack X.action (equivariantChowCharacterTotSpaceProj X χ)
    let mS : StackOver.Hom MX ML := stackActionMixedQuotientMapAlong Tgrp X.stack X.action c
      L.stack L.action (equivariantChowCharacterTotSpaceZero X χ)
    let toQ : StackInGroupoids.Hom MX.X (stackActionQuotient Tgrp X.stack X.action).X :=
      (StackOver.twoFibreProductFst (stackActionQuotientForget Tgrp X.stack X.action) c).left
    let E := stackFiniteLocallyFree_pullback toQ
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))
    ∀ hMX : IsDeligneMumford MX.X,
    ∃ (bundle : AlgebraicVectorBundleTotalSpaceZeroSection MX.X hMX 1 E)
      (φ : StackOver.Hom ML (bundleTotalSpace hMX bundle)),
      φ.left.IsFiberwiseEquiv ∧
      Nonempty
        ((show ML.X.toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor from φ.left) ≫
          (show bundle.total.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from bundle.proj) ≅
          (show ML.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from mP.left)) ∧
      Nonempty
        ((show MX.X.toSchPseudofunctor ⟶ ML.X.toSchPseudofunctor from mS.left) ≫
          (show ML.X.toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor from φ.left) ≅
          (show MX.X.toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor from bundle.zero)) := by
  intro L MX ML mP mS toQ E hMX
  let qX : StackInGroupoids.Hom MX.X (BT).X :=
    (show MX.X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from toQ) ≫
    (show (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor ⟶
        (BT).X.toSchPseudofunctor from (stackActionQuotientForget Tgrp X.stack X.action).left)
  let Eχ := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
  have hE : ∀ (x : MX.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((E.pullback x).rank t) = 1 := fun x t =>
    stackFiniteLocallyFree_pullback_rank toQ _ 1 (fun y s =>
      stackFiniteLocallyFree_pullback_rank
        (stackActionQuotientForget Tgrp X.stack X.action).left Eχ 1
        (fun z w => torusCharacterLine_rank χ z w) y s) x t
  obtain ⟨bundle, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec MX.X hMX 1 E hE
  obtain ⟨α, hα, ⟨iP⟩, ⟨iS⟩⟩ := equivariantChowCharacterTotSpace_action_equiv X χ
  let A1 := equivariantChowCharacterAffineLine (k := k) χ
  let Pt := equivariantChowPoint (k := k) r
  have h0 := stackActionQuotient_twoFibreProduct_isTwoCartesian Tgrp Pt.stack X.stack A1.stack
    L.stack Pt.action X.action A1.action L.action (equivariantChowToPoint X)
    (equivariantChowToPoint A1) α hα
  obtain ⟨eP⟩ := stackActionQuotientMap_congr Tgrp L.stack X.stack L.action X.action _
    (equivariantChowCharacterTotSpaceProj X χ) iP
  obtain ⟨eS⟩ := stackActionQuotientMap_congr Tgrp L.stack A1.stack L.action A1.action _
    (equivariantChowCharacterTotSpaceSnd X χ) iS
  have h1 := isTwoCartesian_of_iso_top_bot eP (Iso.refl _) h0
  have h2 := isTwoCartesian_of_iso_top_bot eS (Iso.refl _) (isTwoCartesian_swap h1)
  have hpt := stackActionQuotientForget_point_isFiberwiseEquiv Tgrp Pt.stack Pt.action
    (equivariantChowPoint_action (k := k) r)
  have hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((stackActionQuotientForget Tgrp Pt.stack Pt.action).left.app b).toFunctor.Full ∧
        ((stackActionQuotientForget Tgrp Pt.stack Pt.action).left.app b).toFunctor.Faithful := by
    intro b
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hpt b.as.unop
    exact ⟨this.full, this.faithful⟩
  have h3 := isTwoCartesian_comp_full
    (v := (stackActionQuotientForget Tgrp Pt.stack Pt.action).left) hv h2
  obtain ⟨fX⟩ := stackActionQuotientMap_forget_iso Tgrp X.stack Pt.stack X.action Pt.action
    (equivariantChowToPoint X)
  obtain ⟨fA⟩ := stackActionQuotientMap_forget_iso Tgrp A1.stack Pt.stack A1.action Pt.action
    (equivariantChowToPoint A1)
  have h4 := isTwoCartesian_of_iso_top_bot (Iso.refl _) fX h3
  have h5 := isTwoCartesian_of_iso_top_bot (Iso.refl _) fA (isTwoCartesian_swap h4)
  have hquot := isTwoCartesian_swap h5
  have hm := isTwoCartesian_swap (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp L.stack
    L.action c X.stack X.action (equivariantChowCharacterTotSpaceProj X χ))
  have hsq := isTwoCartesian_paste_left (top' := _) (bottom' := qX) hquot hm rfl rfl
  let N := bundleSectionSheaf (BT).X Eχ
  let N' := bundleSectionSheaf MX.X E
  obtain ⟨αN⟩ := exists_bundleSectionSheaf_pullback_pullback_iso toQ
    (stackActionQuotientForget Tgrp X.stack X.action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)
  obtain ⟨e, he⟩ := torusCharacterLine_quotient_elements (k := k) χ
  have key : ∀ (P : (BT).X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u)
      (_ : P = Eχ.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat),
      ∃ e' : (stackActionQuotient Tgrp A1.stack A1.action).X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
          P.Elements, e'.IsEquivalence ∧
        e' ⋙ Functor.Elements.π P =
          (map (stackActionQuotientForget Tgrp A1.stack A1.action).left).op := by
    intro P hP
    subst hP
    exact ⟨e.functor, inferInstance, he⟩
  obtain ⟨e', he'1, he'2⟩ := key (N.obj ⋙ CategoryTheory.forget AddCommGrpCat)
    (by simp only [N, bundleSectionSheaf_obj])
  obtain ⟨φ₀, hφ₀, ⟨j⟩⟩ := @exists_fiberwiseEquiv_sectionStack_of_isTwoCartesian
    _ _ _ _ _ _ _ _ hsq N N' αN e' he'1 he'2
  have hsp := (equivariantChowCharacterTotSpace_maps_properties X χ).2.2.2
  obtain ⟨cP⟩ := mixedQuotientMap_comp_id_iso X L (equivariantChowCharacterTotSpaceZero X χ)
    (equivariantChowCharacterTotSpaceProj X χ) hsp.some c
  let mSs : MX.X.toSchPseudofunctor ⟶ ML.X.toSchPseudofunctor := mS.left
  let mPs : ML.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor := mP.left
  let V := (cartesianBundleSectionStack MX.X N').1
  let proj : V.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor :=
    (cartesianBundleSectionStack MX.X N').2.1
  let f₀ : ML.X.toSchPseudofunctor ⟶ V.toSchPseudofunctor := φ₀
  have j' : f₀ ≫ proj ≅ mPs := j
  let θ : (mSs ≫ f₀) ≫ proj ≅ 𝟙 MX.X.toSchPseudofunctor :=
    Bicategory.associator mSs f₀ proj ≪≫ Bicategory.whiskerLeftIso mSs j' ≪≫ cP
  obtain ⟨T, hTp, hT, ⟨z⟩⟩ := exists_cartesianBundleSectionStack_translation_to_zero N'
    (mSs ≫ f₀) θ
  let f : ML.X.toSchPseudofunctor ⟶ V.toSchPseudofunctor := f₀ ≫ T
  let fp : f ≫ proj ≅ mPs :=
    Bicategory.associator f₀ T proj ≪≫ Bicategory.whiskerLeftIso f₀ (eqToIso hTp) ≪≫ j'
  let fz : mSs ≫ f ≅ (cartesianBundleSectionStack MX.X N').2.2 :=
    (Bicategory.associator mSs f₀ T).symm ≪≫ z
  let φ : StackOver.Hom ML (bundleTotalSpace hMX bundle) :=
    StackOver.Hom.mk' (𝒳 := ML) (𝒴 := bundleTotalSpace hMX bundle) f (by
      intro U x
      have h1 := (bundleProj hMX bundle).str_app U ((f.app (.mk (op U))).toFunctor.obj x)
      have h2 := StacksBridge.str_eq_of_hom MX
        ((Pseudofunctor.StrongTrans.isoApp fp (.mk (op U))).hom.toNatTrans.app x)
      have h3 := mP.str_app U x
      exact h1.symm.trans (h2.trans h3))
  refine ⟨bundle, φ, ?_, ⟨fp⟩, ⟨fz⟩⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro U
  have h1 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hφ₀ U
  have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hT U
  change ((f₀.app (.mk (op U))).toFunctor ⋙ (T.app (.mk (op U))).toFunctor).IsEquivalence
  have : (f₀.app (.mk (op U))).toFunctor.IsEquivalence := h1
  have : (T.app (.mk (op U))).toFunctor.IsEquivalence := h2
  infer_instance

end HodgeAtoms.Stack

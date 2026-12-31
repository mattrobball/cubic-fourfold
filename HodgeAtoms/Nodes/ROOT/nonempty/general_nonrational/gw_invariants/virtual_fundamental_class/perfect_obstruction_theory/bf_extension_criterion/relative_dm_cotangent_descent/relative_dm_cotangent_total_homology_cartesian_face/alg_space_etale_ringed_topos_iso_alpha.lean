module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- On an affine étale chart `V` of `X`, every ringed-topos automorphism of the small étale
ringed-topos morphism induced by `c : Y ⟶ X` acts as the identity on the inverse image of
the sheafified representable of `V`. -/
private theorem algSpaceEtaleRingedTopos_iso_alpha_affine {X Y : AlgSpace.{u}} (c : Y ⟶ X) :
    let H := inducedEtaleRingedToposMorphism (SpaceMap c)
      (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    let SX := presheafToSheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor) (Type (u + 1))
    ∀ (e : Sheaf.RingedToposMorphism.Iso H H)
      (A : Scheme.{u}) [IsAffine A]
      (V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor),
      V.V = AlgSpace.ofScheme.obj A →
      e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V)) =
        𝟙 (H.geometric.L.obj (SX.obj (yoneda.obj V))) := by
  intro H SX e A _ V hVA
  let hX := algebraicSpace_isDeligneMumford X
  let hY := algebraicSpace_isDeligneMumford Y
  let J := etaleTopology (ofAlgSpace X).toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace Y).toSchPseudofunctor
  let spi := sectionPairsToEtaleInverseImage hX hY (SpaceMap c) V
  have hspiIso : IsIso spi := relativeCechSquareAugmentation_sectionPairs_isIso hX hY (SpaceMap c) V
  apply (cancel_epi spi).1
  rw [Category.comp_id]
  apply Sheaf.hom_ext
  ext W q
  cases W with | op W =>
  -- Cover `W` by an étale atlas `aW : U ⟶ W.V` from a scheme `U`, and use sheaf separation.
  obtain ⟨U, aW, haW⟩ := W.V.property.exists_etaleAtlas
  let φW : AlgSpace.ofScheme.obj U ⟶ W.V := ObjectProperty.homMk aW
  have hφW_et : IsEtaleSpaceHom φW := isEtaleSpaceHom_of_etaleAtlas φW haW
  have hφW_rep : IsRepresentableWith (HoldsViaSome @Etale) (SpaceMap φW) :=
    (isEtaleSpaceHom_iff φW).mp hφW_et
  let W₀ : AlgebraicSpaceEtaleObject (ofAlgSpace Y).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U, SpaceMap φW ≫ W.v, compositionRepresentableEtale _ _ hφW_rep W.isEtale⟩
  let jW : W₀ ⟶ W := ⟨φW, Iso.refl _⟩
  have hcovW : Sieve.ofArrows (fun _ : Unit => W₀) (fun _ => jW) ∈ K W := by
    refine etaleTopology_sieve_mem_of_pointSurj ?_ ?_
    · intro Z f _
      exact isEtaleSpaceHom_of_stackMaps_repEtale f.φ Z.v W.v f.iso Z.isEtale W.isEtale
    · intro x
      obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift haW x
      refine ⟨W₀, jW, ⟨W₀, 𝟙 W₀, jW, Presieve.ofArrows.mk (), Category.id_comp jW⟩,
        Points.map (yoneda.map (U.affineCover.f i)) y, ?_⟩
      change Points.map aW (Points.map (yoneda.map (U.affineCover.f i)) y) = x
      rw [← pointsMap_comp]
      exact hy
  let target := H.geometric.L.obj (SX.obj (yoneda.obj V))
  let lhs : target.obj.obj (op W) :=
    (spi ≫ e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V))).hom.app (op W) q
  let rhs : target.obj.obj (op W) := spi.hom.app (op W) q
  change lhs = rhs
  -- Show agreement at `W₀` first, then deduce agreement at `W` via sheaf separation.
  have hAtW₀ : target.obj.map jW.op lhs = target.obj.map jW.op rhs := by
    let q₀ : ((sectionPairFunctor (SpaceMap c) hX hY).obj V).obj.obj (op W₀) :=
      ((sectionPairFunctor (SpaceMap c) hX hY).obj V).obj.map jW.op q
    have hNat1 : target.obj.map jW.op lhs =
        (e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V))).hom.app (op W₀)
          (spi.hom.app (op W₀) q₀) := by
      have h1 := (spi ≫ e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V))).hom.naturality_apply jW.op q
      exact h1.symm
    have hNat2 : target.obj.map jW.op rhs = spi.hom.app (op W₀) q₀ :=
      (spi.hom.naturality_apply jW.op q).symm
    rw [hNat1, hNat2]
    let q' : ((sectionPairFunctor (SpaceMap c) hX hY).obj V).obj.obj (op W₀) :=
      (inv spi).hom.app (op W₀)
        ((e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V))).hom.app (op W₀)
          (spi.hom.app (op W₀) q₀))
    have hq' : spi.hom.app (op W₀) q' =
        (e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V))).hom.app (op W₀)
          (spi.hom.app (op W₀) q₀) := by
      change (inv spi ≫ spi).hom.app (op W₀) _ = _
      rw [IsIso.inv_hom_id]; rfl
    rw [← hq']
    congr 1
    apply spSectionPair_ext (SpaceMap c) V W₀
    -- Compare `q'.1, q₀.1 : AlgSpace.ofScheme.obj U ⟶ V.V = AlgSpace.ofScheme.obj A`.
    have hGF : ∀ s : globalFunctions V.V.obj,
        globalFunctionsMap q'.1.hom s = globalFunctionsMap q₀.1.hom s := by
      let toShX := toSheafify J (structurePresheaf (ofAlgSpace X).toSchPseudofunctor)
      let toShY := toSheafify K (structurePresheaf (ofAlgSpace Y).toSchPseudofunctor)
      have hSh := EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace Y) hY
      have : IsIso toShY := isIso_toSheafify K hSh
      let iso := asIso (toShY.app (op W₀))
      have hcancel : ∀ a, iso.inv (toShY.app (op W₀) a) = a := fun a => by
        change (iso.hom ≫ iso.inv) a = a
        rw [iso.hom_inv_id]; rfl
      intro s
      let x := toShX.app (op V) s
      have htm := pulledBackRingSections_twoMorphism e.toGeometricIso H.structureMap
        (spi.hom.app (op W₀) q₀) x
      rw [e.structureMap_compat] at htm
      have hpb : cotangentPulledBackRingSections H.geometric H.structureMap
          (spi.hom.app (op W₀) q') x =
          cotangentPulledBackRingSections H.geometric H.structureMap
          (spi.hom.app (op W₀) q₀) x := by
        rw [hq', ← htm]
        exact ((ringedInverseImage_sections_locally_pulledBack H.geometric
          (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)).2 H.structureMap
          (spi.hom.app (op W₀) q₀) x).symm
      have h1 : cotangentPulledBackRingSections H.geometric H.structureMap
          (spi.hom.app (op W₀) q') x =
          toShY.app (op W₀) (globalFunctionsMap q'.1.hom s) :=
        (sectionPairRingEvaluation (X := ofAlgSpace X) (X' := ofAlgSpace Y)
          (SpaceMap c) hX hY).2 V W₀ q' s
      have h2 : cotangentPulledBackRingSections H.geometric H.structureMap
          (spi.hom.app (op W₀) q₀) x =
          toShY.app (op W₀) (globalFunctionsMap q₀.1.hom s) :=
        (sectionPairRingEvaluation (X := ofAlgSpace X) (X' := ofAlgSpace Y)
          (SpaceMap c) hX hY).2 V W₀ q₀ s
      have hEqSheaf := h1.symm.trans (hpb.trans h2)
      exact (hcancel _).symm.trans ((congrArg (fun z => iso.inv z) hEqSheaf).trans (hcancel _))
    -- Transport along `hVA : V.V = AlgSpace.ofScheme.obj A`.
    cases V with | mk VV Vv Vh =>
    dsimp only at hVA
    subst hVA
    let f₁ : U ⟶ A := yoneda.preimage q'.1.hom
    let f₂ : U ⟶ A := yoneda.preimage q₀.1.hom
    have hf₁ : yoneda.map f₁ = q'.1.hom := yoneda.map_preimage q'.1.hom
    have hf₂ : yoneda.map f₂ = q₀.1.hom := yoneda.map_preimage q₀.1.hom
    have hΓ : Scheme.Γ.map f₁.op = Scheme.Γ.map f₂.op := by
      ext r
      let s := (representedGlobalSectionsEvaluation A).symm r
      have hs : s.1 ((yoneda.obj A).elementsMk (op A) (𝟙 A)) = r := by
        rw [← representedGlobalSectionsEvaluation_apply]
        exact RingEquiv.apply_symm_apply _ r
      have h1 := etaleChartPullback_globalFunctionsMap_eval f₁ s r hs
      have h2 := etaleChartPullback_globalFunctionsMap_eval f₂ s r hs
      have hGF' : globalFunctionsMap (yoneda.map f₁) s = globalFunctionsMap (yoneda.map f₂) s := by
        rw [hf₁, hf₂]
        exact hGF s
      have h3 := congrArg (fun g : globalFunctions (yoneda.obj U) =>
        g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) hGF'
      exact h1.symm.trans (h3.trans h2)
    have hfEq : f₁ = f₂ := by
      apply (cancel_mono A.isoSpec.hom).1
      apply AlgebraicGeometry.ext_to_Spec (R := Γ(A, ⊤))
      rw [op_comp, op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hΓ]
    apply InducedCategory.hom_ext
    exact hf₁.symm.trans ((congrArg yoneda.map hfEq).trans hf₂)
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1 target.property).isSeparated
    (Sieve.ofArrows (fun _ : Unit => W₀) (fun _ => jW)) hcovW
  apply hsep.ext
  intro Z g hg
  obtain ⟨W₁, g', f', ⟨⟨⟩⟩, rfl⟩ := hg
  calc target.obj.map (g' ≫ jW).op lhs
      = target.obj.map g'.op (target.obj.map jW.op lhs) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    _ = target.obj.map g'.op (target.obj.map jW.op rhs) := congrArg _ hAtW₀
    _ = target.obj.map (g' ≫ jW).op rhs := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl

/-- Every ringed-topos automorphism of the small étale ringed-topos morphism induced by
a morphism of algebraic spaces acts as the identity on inverse images of sheaves. -/
theorem algSpaceEtaleRingedTopos_iso_alpha_app {X Y : AlgSpace.{u}} (c : Y ⟶ X) :
    let H := inducedEtaleRingedToposMorphism (SpaceMap c)
      (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    ∀ (e : Sheaf.RingedToposMorphism.Iso H H)
      (Q : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor) (Type (u + 1))),
      e.toGeometricIso.alpha.hom.app Q = 𝟙 (H.geometric.L.obj Q) := by
  intro H e Q
  let Ysp : AlgSpace.{u} := Y
  let hX := algebraicSpace_isDeligneMumford X
  let hY := algebraicSpace_isDeligneMumford Y
  let J := etaleTopology (ofAlgSpace X).toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace Y).toSchPseudofunctor
  let SX := presheafToSheaf J (Type (u + 1))
  let : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  -- Cover any chart `V` of `X` by affine charts `V_i` and cancel the epi.
  have hRep : ∀ V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor,
      e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj V)) = 𝟙 _ := by
    intro V
    obtain ⟨U, aV, haV⟩ := V.V.property.exists_etaleAtlas
    let Vchart (i : U.affineCover.I₀) : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
      let φ : AlgSpace.ofScheme.obj (U.affineCover.X i) ⟶ V.V :=
        ObjectProperty.homMk (yoneda.map (U.affineCover.f i) ≫ aV)
      have h1 : IsRepresentableWith (HoldsViaSome @Etale)
          (SpaceMap (AlgSpace.ofScheme.map (U.affineCover.f i))) :=
        (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map (U.affineCover.f i))).mp
          ((HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff U (U.affineCover.X i)
            (U.affineCover.f i)).mp inferInstance)
      have h2 : IsRepresentableWith (HoldsViaSome @Etale)
          (SpaceMap (ObjectProperty.homMk aV : AlgSpace.ofScheme.obj U ⟶ V.V)) :=
        (isEtaleSpaceHom_iff _).mp (isEtaleSpaceHom_of_etaleAtlas (ObjectProperty.homMk aV) haV)
      have hφ : IsRepresentableWith (HoldsViaSome @Etale) (SpaceMap φ) := by
        have hcomp : SpaceMap φ =
            (SpaceMap (AlgSpace.ofScheme.map (U.affineCover.f i))).vcomp
              (SpaceMap (ObjectProperty.homMk aV : AlgSpace.ofScheme.obj U ⟶ V.V)) :=
          ofPresheafHom_comp_algSpace
            (A := AlgSpace.ofScheme.obj (U.affineCover.X i))
            (B := AlgSpace.ofScheme.obj U) (C := V.V)
            (yoneda.map (U.affineCover.f i)) aV
        rw [hcomp]
        exact compositionRepresentableEtale _ _ h1 h2
      ⟨AlgSpace.ofScheme.obj (U.affineCover.X i), SpaceMap φ ≫ V.v,
        compositionRepresentableEtale _ _ hφ V.isEtale⟩
    let kChart (i : U.affineCover.I₀) : Vchart i ⟶ V :=
      ⟨ObjectProperty.homMk (yoneda.map (U.affineCover.f i) ≫ aV), Iso.refl _⟩
    let S : Sieve V := Sieve.ofArrows Vchart kChart
    have hS : S ∈ J V := by
      refine etaleTopology_sieve_mem_of_pointSurj ?_ ?_
      · intro W f _
        exact isEtaleSpaceHom_of_stackMaps_repEtale f.φ W.v V.v f.iso W.isEtale V.isEtale
      · intro x
        obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift haV x
        exact ⟨Vchart i, kChart i,
          ⟨Vchart i, 𝟙 (Vchart i), kChart i, Presieve.ofArrows.mk i, Category.id_comp _⟩, y, hy⟩
    have hEpiS := HodgeAtoms.Stack.sectionPair_coveringSieve_epi (SpaceMap c) hX hY V S hS
    have hspiV : IsIso (sectionPairsToEtaleInverseImage hX hY (SpaceMap c) V) :=
      relativeCechSquareAugmentation_sectionPairs_isIso hX hY (SpaceMap c) V
    apply (cancel_epi (sectionPairsToEtaleInverseImage hX hY (SpaceMap c) V)).1
    apply hEpiS.left_cancellation
    apply Sigma.hom_ext
    intro t
    rw [reassoc_of% Sigma.ι_comp_desc, reassoc_of% Sigma.ι_comp_desc, Category.comp_id]
    rcases t with ⟨⟨W, f⟩, hf⟩
    obtain ⟨W₁, g, f', ⟨i⟩, hfeq⟩ := hf
    dsimp only at hfeq ⊢
    rw [← hfeq]
    have hnat1 := (sectionPairRingEvaluation (X := ofAlgSpace X) (X' := ofAlgSpace Ysp)
      (SpaceMap c) hX hY).1 (g ≫ kChart i)
    have hfac : SX.map (yoneda.map (g ≫ kChart i)) =
        SX.map (yoneda.map g) ≫ SX.map (yoneda.map (kChart i)) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hAffI : e.toGeometricIso.alpha.hom.app (SX.obj (yoneda.obj (Vchart i))) = 𝟙 _ :=
      algSpaceEtaleRingedTopos_iso_alpha_affine c e (U.affineCover.X i) (Vchart i) rfl
    rw [reassoc_of% hnat1, hnat1, hfac, CategoryTheory.Functor.map_comp, Category.assoc]
    erw [e.toGeometricIso.alpha.hom.naturality (SX.map (yoneda.map (kChart i))),
      hAffI, Category.id_comp]
  -- Extend from sheafified representables to all sheaves via left Kan extension.
  have hAlphaHom : e.toGeometricIso.alpha.hom = 𝟙 H.geometric.L := by
    let G := SX ⋙ H.geometric.L
    have : PreservesColimitsOfSize.{u + 1, u + 1} G :=
      ((sheafificationAdjunction J (Type (u + 1))).comp H.geometric.adj).leftAdjoint_preservesColimits
    let Psh := (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)
    let Yf : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor ⥤ Psh :=
      uliftYoneda.{u + 1, u + 1}
    let i : Yf ≅ yoneda := uliftYonedaIsoYoneda.{u + 1, u + 1}
    let i₁ := Functor.isoWhiskerRight i G
    have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} i₁
    let Qsh := Sheaf J (Type (u + 1))
    let Esh := Sheaf K (Type (u + 1))
    let descent := Localization.fullyFaithfulWhiskeringLeft (C := Psh) (D := Qsh) SX
      (GrothendieckTopology.W J (A := Type (u + 1))) Esh
    apply descent.map_injective
    apply Functor.hom_ext_of_isLeftKanExtension G i₁.inv
    apply NatTrans.ext
    funext V
    have hn := (Functor.whiskerLeft SX e.toGeometricIso.alpha.hom).naturality (i.inv.app V)
    change i₁.inv.app V ≫ e.toGeometricIso.alpha.hom.app (SX.obj (Yf.obj V)) =
      i₁.inv.app V ≫ 𝟙 _
    dsimp only [Functor.comp_obj, Functor.whiskerLeft_app, i₁, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, NatTrans.comp_app] at hn ⊢
    rw [hn, hRep V, Category.id_comp, Category.comp_id]
  exact congrArg (fun t => t.app Q) hAlphaHom


end HodgeAtoms.Stack

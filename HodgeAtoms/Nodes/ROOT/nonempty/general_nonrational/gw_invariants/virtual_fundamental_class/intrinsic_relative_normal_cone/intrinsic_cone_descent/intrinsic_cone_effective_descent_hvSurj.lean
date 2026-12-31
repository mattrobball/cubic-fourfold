module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleAffineRefinement
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_common_extension

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Joint surjectivity of the relative embedding charts, pulled back to an étale atlas
of `X`: there is an atlas index type and a chart per atlas point such that every point
of `X` lifts étale locally to one of these charts. -/
theorem intrinsicConeEffectiveDescentHvSurj {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (S : StackOver Base)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    ∃ (U0 : Scheme.{0}) (cOf : U0 → RelativeConeEmbeddingChart p),
      ∀ (T : Scheme.{0})
        (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ a : R.I₀,
          ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
            (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map
              (R.f a).op.toLoc).toFunctor.obj x) := by
  obtain ⟨U0, p0, hp0Etale, hp0Surj⟩ := hX.exists_etale_atlas
  have hc : ∀ ξ : U0, ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource p0)
      (y : Points R.space), Points.map R.toBase y = schemePoint U0 ξ :=
    fun ξ => joint U0 p0 ξ
  choose cOf ROf yOf hOf using hc
  have hvSurj : ∀ (T : Scheme.{0}) (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
          (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj x) := by
    intro T x
    choose V aV haV using fun ξ => (ROf ξ).isAlgebraicSpace.exists_etaleAtlas
    set gξ : ∀ ξ, V ξ ⟶ U0 :=
      fun ξ => (aV ξ ≫ (ROf ξ).toBase).app (op (V ξ)) (𝟙 (V ξ)) with hgξdef
    set uξ : ∀ ξ, V ξ ⟶ (cOf ξ).U :=
      fun ξ => (aV ξ ≫ (ROf ξ).toSource).app (op (V ξ)) (𝟙 (V ξ)) with huξdef
    have hgyoneda : ∀ ξ, yoneda.map (gξ ξ) = aV ξ ≫ (ROf ξ).toBase := by
      intro ξ
      ext ⟨S⟩ f
      have hnat := (aV ξ ≫ (ROf ξ).toBase).naturality_apply f.op (𝟙 (V ξ))
      simp only [hgξdef] at hnat ⊢
      simp at hnat
      exact hnat.symm
    have huyoneda : ∀ ξ, yoneda.map (uξ ξ) = aV ξ ≫ (ROf ξ).toSource := by
      intro ξ
      ext ⟨S⟩ f
      have hnat := (aV ξ ≫ (ROf ξ).toSource).naturality_apply f.op (𝟙 (V ξ))
      simp only [huξdef] at hnat ⊢
      simp at hnat
      exact hnat.symm
    have htoBase : ∀ ξ, HoldsViaSome @Etale (ROf ξ).toBase := by
      intro ξ
      obtain ⟨Rgood, hgood⟩ := (cOf ξ).etale.2.2 U0 p0
      exact holdsViaSome_toBase_of_spaceRep_iso hgood
    have hp0Smooth : IsRepresentableWith (HoldsViaSome @Smooth) p0 := by
      obtain ⟨hV, hG, hrep⟩ := hp0Etale
      refine ⟨hV, hG, fun T' t' => ?_⟩
      obtain ⟨R', hR'⟩ := hrep T' t'
      obtain ⟨π, hπ⟩ := (HodgeAtoms.Stack.holdsViaSome_iff_exists _).mp hR'
      exact ⟨R', (HodgeAtoms.Stack.holdsViaSome_iff_exists _).mpr ⟨π, by haveI := hπ; infer_instance⟩⟩
    obtain ⟨cov, e, s, hε, heEt, heSurj⟩ := HodgeAtoms.Stack.StacksBridge.atlasLift_exists (𝒳 := StackOver.ofSlice F hF hStk)
      ⟨U0, p0, hp0Smooth, hp0Surj⟩ x
    choose πR hπR using fun ξ => (HodgeAtoms.Stack.holdsViaSome_iff_exists (ROf ξ).toBase).mp
      (htoBase ξ)
    set uπ : ∀ ξ, (πR ξ).U ⟶ U0 := fun ξ =>
      yoneda.preimage ((πR ξ).a ≫ (ROf ξ).toBase) with huπdef
    have huπ : ∀ ξ, yoneda.map (uπ ξ) = (πR ξ).a ≫ (ROf ξ).toBase :=
      fun ξ => yoneda.map_preimage _
    have huπEt : ∀ ξ, Etale (uπ ξ) := fun ξ => hπR ξ
    set πU : ∀ ξ, Scheme.{0} := fun ξ => pullback (uπ ξ) s with hπUdef
    set aπ : ∀ ξ, yoneda.obj (πU ξ) ⟶ pullback (ROf ξ).toBase (yoneda.map s) := fun ξ =>
      pullback.lift (yoneda.map (pullback.fst (uπ ξ) s) ≫ (πR ξ).a)
        (yoneda.map (pullback.snd (uπ ξ) s)) (by
          rw [Category.assoc, ← huπ ξ, ← yoneda.map_comp, pullback.condition,
            yoneda.map_comp]) with haπdef
    have haπfst : ∀ ξ, aπ ξ ≫ pullback.fst (ROf ξ).toBase (yoneda.map s) =
        yoneda.map (pullback.fst (uπ ξ) s) ≫ (πR ξ).a := fun ξ => pullback.lift_fst _ _ _
    have haπsnd : ∀ ξ, aπ ξ ≫ pullback.snd (ROf ξ).toBase (yoneda.map s) =
        yoneda.map (pullback.snd (uπ ξ) s) := fun ξ => pullback.lift_snd _ _ _
    have hsq : ∀ ξ, IsPullback (yoneda.map (pullback.fst (uπ ξ) s)) (aπ ξ) ((πR ξ).a)
        (pullback.fst (ROf ξ).toBase (yoneda.map s)) := by
      intro ξ
      have hsch : IsPullback (yoneda.map (pullback.fst (uπ ξ) s))
          (yoneda.map (pullback.snd (uπ ξ) s)) (yoneda.map (uπ ξ)) (yoneda.map s) :=
        (IsPullback.of_hasPullback (uπ ξ) s).map yoneda
      have hw : yoneda.map (pullback.fst (uπ ξ) s) ≫ (πR ξ).a =
          aπ ξ ≫ pullback.fst (ROf ξ).toBase (yoneda.map s) := (haπfst ξ).symm
      have hcompat : ∀ (q : PullbackCone ((πR ξ).a)
          (pullback.fst (ROf ξ).toBase (yoneda.map s))),
          q.fst ≫ yoneda.map (uπ ξ) =
            (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s)) ≫ yoneda.map s := by
        intro q
        calc q.fst ≫ yoneda.map (uπ ξ) = q.fst ≫ ((πR ξ).a ≫ (ROf ξ).toBase) := by
              rw [← huπ ξ]
          _ = (q.snd ≫ pullback.fst (ROf ξ).toBase (yoneda.map s)) ≫ (ROf ξ).toBase := by
              rw [← Category.assoc, q.condition]
          _ = (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s)) ≫ yoneda.map s := by
              rw [Category.assoc, pullback.condition, ← Category.assoc]
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
        (fun q => hsch.lift q.fst (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s))
          (hcompat q))
        (fun q => hsch.lift_fst _ _ _) (fun q => by
          apply pullback.hom_ext
          · calc ((hsch.lift q.fst (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s))
                    (hcompat q) ≫ aπ ξ) ≫ pullback.fst (ROf ξ).toBase (yoneda.map s))
                = q.fst ≫ (πR ξ).a := by
                  rw [Category.assoc, ← hw, ← Category.assoc, hsch.lift_fst]
              _ = q.snd ≫ pullback.fst (ROf ξ).toBase (yoneda.map s) := q.condition
          · calc ((hsch.lift q.fst (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s))
                    (hcompat q) ≫ aπ ξ) ≫ pullback.snd (ROf ξ).toBase (yoneda.map s))
                = q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s) := by
                  rw [Category.assoc, haπsnd ξ, hsch.lift_snd]) ?_⟩⟩
      intro q m hm1 hm2
      apply hsch.hom_ext
      · rw [hm1, hsch.lift_fst]
      · calc m ≫ yoneda.map (pullback.snd (uπ ξ) s)
            = m ≫ aπ ξ ≫ pullback.snd (ROf ξ).toBase (yoneda.map s) := by
              rw [haπsnd ξ]
          _ = q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s) := by
              rw [← Category.assoc, hm2]
          _ = hsch.lift q.fst (q.snd ≫ pullback.snd (ROf ξ).toBase (yoneda.map s))
              (hcompat q) ≫ yoneda.map (pullback.snd (uπ ξ) s) := (hsch.lift_snd _ _ _).symm
    have haπEtale : ∀ ξ, EtaleAtlas (aπ ξ) := fun ξ =>
      etaleAtlas_baseChange (hsq ξ) (πR ξ).isEtaleAtlas
    set πpres : ∀ ξ, EtalePresentation (pullback (ROf ξ).toBase (yoneda.map s)) :=
      fun ξ => ⟨πU ξ, aπ ξ, haπEtale ξ⟩ with hπpresdef
    set πcov : ∀ ξ, πU ξ ⟶ cov := fun ξ => pullback.snd (uπ ξ) s with hπcovdef
    have hπpres : ∀ ξ, Etale (πcov ξ) := by
      intro ξ
      haveI : Etale (uπ ξ) := huπEt ξ
      infer_instance
    have hπcovyoneda : ∀ ξ, yoneda.map (πcov ξ) =
        aπ ξ ≫ pullback.snd (ROf ξ).toBase (yoneda.map s) := fun ξ => (haπsnd ξ).symm
    set W1 : ∀ ξ, Scheme.{0} := fun ξ =>
      (haV ξ).relativelyRepresentable.pullback
        (aπ ξ ≫ Limits.pullback.fst (ROf ξ).toBase (yoneda.map s)) with hW1def
    set pfst : ∀ ξ, W1 ξ ⟶ V ξ := fun ξ =>
      yoneda.preimage ((haV ξ).relativelyRepresentable.fst _) with hpfstdef
    set psnd : ∀ ξ, W1 ξ ⟶ πU ξ := fun ξ =>
      (haV ξ).relativelyRepresentable.snd _ with hpsnddef
    have hrepw : ∀ ξ, yoneda.map (pfst ξ) ≫ aV ξ =
        yoneda.map (psnd ξ) ≫ (aπ ξ ≫ Limits.pullback.fst (ROf ξ).toBase (yoneda.map s)) := by
      intro ξ
      rw [hpfstdef, yoneda.map_preimage]
      exact (haV ξ).relativelyRepresentable.w _
    have hpiececov : ∀ ξ, pfst ξ ≫ gξ ξ = psnd ξ ≫ πcov ξ ≫ s := by
      intro ξ
      apply Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
      rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_comp, hgyoneda ξ, hπcovyoneda ξ,
        ← Category.assoc, ← Category.assoc, hrepw ξ]
      simp only [CategoryTheory.Category.assoc, pullback.condition]
    have hpieceEt : ∀ ξ, Etale (psnd ξ ≫ πcov ξ) := by
      intro ξ
      haveI : Etale (psnd ξ) := (haV ξ).etale_snd _
      haveI : Etale (πcov ξ) := hπpres ξ
      infer_instance
    have hpieceIso : ∀ ξ, Nonempty
        (((cOf ξ).toSource.app ⟨op (W1 ξ)⟩).toFunctor.obj (schemePt (pfst ξ ≫ uξ ξ)) ≅
          (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map ((psnd ξ ≫ πcov ξ) ≫ e).op.toLoc).toFunctor.obj x)) := by
      intro ξ
      set ptW1 := (aV ξ).app (op (W1 ξ)) (pfst ξ) with hptW1def
      have htoS : (ROf ξ).toSource.app (op (W1 ξ)) ptW1 = pfst ξ ≫ uξ ξ := by
        have h1 : (aV ξ ≫ (ROf ξ).toSource).app (op (W1 ξ)) (pfst ξ) = pfst ξ ≫ uξ ξ := by
          rw [← huyoneda ξ]
          rfl
        simpa [hptW1def] using h1
      have htoB' : (ROf ξ).toBase.app (op (W1 ξ)) ptW1 = pfst ξ ≫ gξ ξ := by
        have h1 : (aV ξ ≫ (ROf ξ).toBase).app (op (W1 ξ)) (pfst ξ) = pfst ξ ≫ gξ ξ := by
          rw [← hgyoneda ξ]
          rfl
        simpa [hptW1def] using h1
      refine ⟨?_⟩
      calc ((cOf ξ).toSource.app ⟨op (W1 ξ)⟩).toFunctor.obj (schemePt (pfst ξ ≫ uξ ξ))
          ≅ ((p0.app ⟨op (W1 ξ)⟩).toFunctor.obj (schemePt (pfst ξ ≫ gξ ξ))) := by
            rw [← htoS, ← htoB', ← (ROf ξ).objOf_fst ptW1, ← (ROf ξ).objOf_snd ptW1]
            exact ((ROf ξ).objOf ptW1).iso
        _ ≅ (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map (psnd ξ ≫ πcov ξ).op.toLoc).toFunctor.obj
              ((p0.app ⟨op cov⟩).toFunctor.obj (schemePt s))) := by
            rw [hpiececov ξ, ← CategoryTheory.Category.assoc]
            have hpt : schemePt ((psnd ξ ≫ πcov ξ) ≫ s) =
                ((schemeStack U0).toSchPseudofunctor.map
                  (psnd ξ ≫ πcov ξ).op.toLoc).toFunctor.obj (schemePt s) :=
              (schemePt_map _ _).symm
            rw [hpt]
            exact p0.naturalityObjIso (psnd ξ ≫ πcov ξ).op.toLoc (schemePt s)
        _ ≅ (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map ((psnd ξ ≫ πcov ξ) ≫ e).op.toLoc).toFunctor.obj x) := by
            have hε' : (p0.app ⟨op cov⟩).toFunctor.obj (schemePt s) ≅
                (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := by
              rw [schemePt_eq_mk]
              exact hε
            exact ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map
                (psnd ξ ≫ πcov ξ).op.toLoc).toFunctor.mapIso hε' ≪≫
              ((Cat.Hom.toNatIso ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.mapComp
                e.op.toLoc (psnd ξ ≫ πcov ξ).op.toLoc)).app x).symm
    have hfield : ∀ (τ : cov), ∃ (ξ : U0) (L : Scheme.{0}) (_ : IsSpecOfField L)
        (ℓ : L ⟶ W1 ξ), ∀ l : L, (psnd ξ ≫ πcov ξ) (ℓ l) = τ := by
      intro τ
      set ξ := s τ with hξdef
      obtain ⟨K₀, hK₀, pt₀, s₀, hφ₀, hs₀⟩ :=
        pointsYonedaCommonField (ROf ξ).toBase (yOf ξ) (hOf ξ)
      obtain ⟨k₀pt⟩ : Nonempty K₀ := by
        obtain ⟨R, hR, ⟨e₀⟩⟩ := hK₀
        letI : Field R := hR.toField
        exact ⟨e₀.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
      have hξ₀ : s₀ k₀pt = ξ := hs₀ k₀pt
      set φ₁ : U0.residueField ξ →+* K₀.residueField k₀pt :=
        (s₀.residueFieldMap k₀pt).hom.comp (U0.residueFieldCongr hξ₀).symm.hom.hom with hφ₁def
      set φ₂ : U0.residueField ξ →+* cov.residueField τ :=
        (s.residueFieldMap τ).hom with hφ₂def
      obtain ⟨Lr, hLrf, _, q₁, q₂, hq⟩ := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_commonExtension
        (U0.residueField ξ) (K₀.residueField k₀pt) (cov.residueField τ)
        (Spec.map (CommRingCat.ofHom φ₁)) (Spec.map (CommRingCat.ofHom φ₂))
      letI : Field Lr := hLrf
      let K₁ : Scheme.{0} := Spec (CommRingCat.of Lr)
      have hK₁ : IsSpecOfField K₁ := ⟨CommRingCat.of Lr, Field.toIsField Lr, ⟨Iso.refl K₁⟩⟩
      set i₁ : K₁ ⟶ K₀ := q₁ ≫ K₀.fromSpecResidueField k₀pt with hi₁def
      set i₂ : K₁ ⟶ cov := q₂ ≫ cov.fromSpecResidueField τ with hi₂def
      have hs₁eq : i₁ ≫ s₀ = i₂ ≫ s := by
        have e1 : K₀.fromSpecResidueField k₀pt ≫ s₀ =
            Spec.map (CommRingCat.ofHom φ₁) ≫ U0.fromSpecResidueField ξ := by
          rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
            ← U0.residueFieldCongr_fromSpecResidueField hξ₀,
            ← CategoryTheory.Category.assoc, ← Spec.map_comp]
          congr 1
          congr 1
          ext r <;> simp [hφ₁def]
        have e2 : cov.fromSpecResidueField τ ≫ s =
            Spec.map (CommRingCat.ofHom φ₂) ≫ U0.fromSpecResidueField ξ := by
          rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
          congr 1
        calc i₁ ≫ s₀ = q₁ ≫ (K₀.fromSpecResidueField k₀pt ≫ s₀) := by
              simp only [hi₁def, Category.assoc]
          _ = (q₁ ≫ Spec.map (CommRingCat.ofHom φ₁)) ≫ U0.fromSpecResidueField ξ := by
              rw [e1, Category.assoc]
          _ = (q₂ ≫ Spec.map (CommRingCat.ofHom φ₂)) ≫ U0.fromSpecResidueField ξ := by rw [hq]
          _ = q₂ ≫ (cov.fromSpecResidueField τ ≫ s) := by rw [e2, Category.assoc]
          _ = i₂ ≫ s := by simp only [hi₂def, Category.assoc]
      set pt₁ := (ROf ξ).space.map i₁.op pt₀ with hpt₁def
      have hφpt₁ : (ROf ξ).toBase.app (op K₁) pt₁ = i₁ ≫ s₀ := by
        simp [hpt₁def, NatTrans.naturality_apply, hφ₀]
      set ptW : (Limits.pullback (ROf ξ).toBase (yoneda.map s)).obj (op K₁) :=
        (Limits.pullback.lift (CategoryTheory.yonedaEquiv.symm pt₁) (yoneda.map i₂) (by
          have hcomp : (CategoryTheory.yonedaEquiv.symm pt₁) ≫ (ROf ξ).toBase =
              yoneda.map ((ROf ξ).toBase.app (op K₁) pt₁) := by
            ext ⟨S⟩ f
            simp [CategoryTheory.yonedaEquiv, NatTrans.naturality_apply]
          rw [hcomp, hφpt₁, hs₁eq, yoneda.map_comp])).app (op K₁) (𝟙 K₁) with hptWdef
      have hfstoff : (Limits.pullback.fst (ROf ξ).toBase (yoneda.map s)).app (op K₁) ptW = pt₁ := by
        have h := ConcreteCategory.congr_hom (congrArg (fun α : yoneda.obj K₁ ⟶ (ROf ξ).space => α.app (op K₁))
          (pullback.lift_fst (CategoryTheory.yonedaEquiv.symm pt₁) (yoneda.map i₂)
            (by
              have hcomp : (CategoryTheory.yonedaEquiv.symm pt₁) ≫ (ROf ξ).toBase =
                  yoneda.map ((ROf ξ).toBase.app (op K₁) pt₁) := by
                ext ⟨S⟩ f
                simp [CategoryTheory.yonedaEquiv, NatTrans.naturality_apply]
              rw [hcomp, hφpt₁, hs₁eq, yoneda.map_comp]))) (𝟙 K₁)
        refine h.trans ?_
        simp [CategoryTheory.yonedaEquiv]
      have hsndoff : (Limits.pullback.snd (ROf ξ).toBase (yoneda.map s)).app (op K₁) ptW = i₂ := by
        have h := ConcreteCategory.congr_hom (congrArg (fun α : yoneda.obj K₁ ⟶ yoneda.obj cov => α.app (op K₁))
          (pullback.lift_snd (CategoryTheory.yonedaEquiv.symm pt₁) (yoneda.map i₂)
            (by
              have hcomp : (CategoryTheory.yonedaEquiv.symm pt₁) ≫ (ROf ξ).toBase =
                  yoneda.map ((ROf ξ).toBase.app (op K₁) pt₁) := by
                ext ⟨S⟩ f
                simp [CategoryTheory.yonedaEquiv, NatTrans.naturality_apply]
              rw [hcomp, hφpt₁, hs₁eq, yoneda.map_comp]))) (𝟙 K₁)
        refine h.trans ?_
        simp
      obtain ⟨W₂, hW₂, i₂', t₂, haπ⟩ :=
        etaleAtlasLiftFieldPoint (πpres ξ).isEtaleAtlas hK₁ ptW
      set pt₂ := (ROf ξ).space.map i₂'.op pt₁ with hpt₂def
      obtain ⟨W₃, hW₃, i₃, t₃, hat⟩ := etaleAtlasLiftFieldPoint (haV ξ) hW₂ pt₂
      have hle : yoneda.map t₃ ≫ aV ξ =
          yoneda.map (i₃ ≫ t₂) ≫ (aπ ξ ≫ Limits.pullback.fst (ROf ξ).toBase (yoneda.map s)) := by
        apply CategoryTheory.yonedaEquiv.injective
        show ((yoneda.map t₃ ≫ aV ξ).app (op W₃)) (𝟙 W₃) =
          ((yoneda.map (i₃ ≫ t₂) ≫ (aπ ξ ≫ Limits.pullback.fst _ _)).app (op W₃)) (𝟙 W₃)
        simp only [NatTrans.comp_app]
        show (aV ξ).app (op W₃) t₃ =
          (Limits.pullback.fst (ROf ξ).toBase (yoneda.map s)).app (op W₃)
            ((aπ ξ).app (op W₃) (i₃ ≫ t₂))
        rw [hat]
        have step1 : (aπ ξ).app (op W₃) (i₃ ≫ t₂) =
            (Limits.pullback (ROf ξ).toBase (yoneda.map s)).map i₃.op ((aπ ξ).app (op W₂) t₂) := by
          have h := (aπ ξ).naturality_apply i₃.op t₂
          simpa using h
        rw [step1, haπ, NatTrans.naturality_apply, NatTrans.naturality_apply, hfstoff]
      set ℓ : W₃ ⟶ W1 ξ := (haV ξ).relativelyRepresentable.lift (yoneda.map t₃) (i₃ ≫ t₂) hle
        with hℓdef
      have hliftsnd : ℓ ≫ psnd ξ = i₃ ≫ t₂ :=
        (haV ξ).relativelyRepresentable.lift_snd ..
      have ht2cov : t₂ ≫ πcov ξ = i₂' ≫ i₂ := by
        apply Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
        rw [yoneda.map_comp, yoneda.map_comp, hπcovyoneda ξ, ← Category.assoc]
        have e1 : yoneda.map t₂ ≫ aπ ξ =
            CategoryTheory.yonedaEquiv.symm ((aπ ξ).app (op W₂) t₂) := by
          apply CategoryTheory.yonedaEquiv.injective
          show ((yoneda.map t₂ ≫ aπ ξ).app (op W₂)) (𝟙 W₂) =
            (CategoryTheory.yonedaEquiv.symm ((aπ ξ).app (op W₂) t₂)).app (op W₂) (𝟙 W₂)
          simp [NatTrans.comp_app, CategoryTheory.yonedaEquiv]
        rw [e1, haπ]
        have e2 : CategoryTheory.yonedaEquiv.symm
              ((Limits.pullback (ROf ξ).toBase (yoneda.map s)).map i₂'.op ptW) ≫
            Limits.pullback.snd (ROf ξ).toBase (yoneda.map s) =
            CategoryTheory.yonedaEquiv.symm
              ((Limits.pullback.snd (ROf ξ).toBase (yoneda.map s)).app (op W₂)
                ((Limits.pullback (ROf ξ).toBase (yoneda.map s)).map i₂'.op ptW)) := by
          apply CategoryTheory.yonedaEquiv.injective
          show (((CategoryTheory.yonedaEquiv.symm
              ((Limits.pullback (ROf ξ).toBase (yoneda.map s)).map i₂'.op ptW)) ≫
              Limits.pullback.snd (ROf ξ).toBase (yoneda.map s)).app (op W₂)) (𝟙 W₂) =
            (CategoryTheory.yonedaEquiv.symm
              ((Limits.pullback.snd (ROf ξ).toBase (yoneda.map s)).app (op W₂)
                ((Limits.pullback (ROf ξ).toBase (yoneda.map s)).map i₂'.op ptW))).app
                (op W₂) (𝟙 W₂)
          simp [NatTrans.comp_app, CategoryTheory.yonedaEquiv]
        rw [e2, NatTrans.naturality_apply, hsndoff, yoneda.map_comp]
        apply CategoryTheory.yonedaEquiv.injective
        simp [hi₂def, NatTrans.comp_app, CategoryTheory.yonedaEquiv]
      refine ⟨ξ, W₃, hW₃, ℓ, fun l => ?_⟩
      have htot : ℓ ≫ psnd ξ ≫ πcov ξ = i₃ ≫ i₂' ≫ i₂ := by
        rw [← Category.assoc, hliftsnd, Category.assoc, ht2cov]
      calc (psnd ξ ≫ πcov ξ) (ℓ l) = (ℓ ≫ psnd ξ ≫ πcov ξ) l := rfl
        _ = (i₃ ≫ i₂' ≫ i₂) l := by rw [htot]
        _ = τ := by
            simp only [Scheme.Hom.comp_apply]
            rw [hi₂def]
            simp only [Scheme.Hom.comp_apply]
            exact cov.fromSpecResidueField_apply τ _
    have hRcMem : Presieve.ofArrows W1 (fun ξ => psnd ξ ≫ πcov ξ) ∈
        Scheme.etalePrecoverage cov := by
      refine (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr ⟨fun τ => ?_, fun ξ => hpieceEt ξ⟩
      ·
        obtain ⟨ξ, L, hL, ℓ, hℓ⟩ := hfield τ
        obtain ⟨l₀⟩ : Nonempty L := by
          obtain ⟨R, hR, ⟨e₀⟩⟩ := hL
          letI : Field R := hR.toField
          exact ⟨e₀.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
        exact ⟨ξ, ℓ l₀, hℓ l₀⟩
    set Rc : Scheme.Cover.{0, 0} Scheme.etalePrecoverage cov :=
      ⟨⟨U0, W1, fun ξ => psnd ξ ≫ πcov ξ⟩, hRcMem⟩ with hRcdef
    haveI : Scheme.etalePrecoverage.IsStableUnderComposition :=
      Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_isStableUnderComposition
    refine ⟨(⟨⟨Unit, fun _ => cov, fun _ => e⟩, ?_⟩ :
      Scheme.Cover.{0, 0} Scheme.etalePrecoverage T).bind (fun _ => Rc), fun a => ?_⟩
    · refine (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr
        ⟨fun τ => ⟨⟨⟩, by obtain ⟨τ₀, hτ₀⟩ := heSurj.surj τ; exact ⟨τ₀, hτ₀⟩⟩, fun _ => heEt⟩
    · refine ⟨a.2, ?_⟩
      show (saturatedImage (cOf a.2).toSource).prop ⟨op (W1 a.2)⟩
        ((((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.map
          (((psnd a.2 ≫ πcov a.2) ≫ e).op.toLoc)).toFunctor.obj x))
      exact (saturatedImage_prop_iff _ _ _).mpr
        ⟨schemePt (pfst a.2 ≫ uξ a.2), hpieceIso a.2⟩
  exact ⟨U0, cOf, hvSurj⟩

end HodgeAtoms.Stack

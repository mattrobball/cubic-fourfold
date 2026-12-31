module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.affine_etale_atlas_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.stacks_088U_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_fiber_main_component.main_component_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.alg_space_reduction_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_point_lifts_to_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Properness for a morphism of algebraic spaces (Stacks Project, Morphisms of Algebraic
Spaces, Definition 67.40.1 and Lemma 67.40.2): after every base change along a map from a
scheme to the target, the resulting morphism is proper, i.e. separated, of finite type and
universally closed. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.proper_alg_space_map"]
def IsProperAlgSpaceMap {X Y : AlgSpace.{u}} (f : X.obj ⟶ Y.obj) : Prop :=
  ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ Y.obj),
    IsProperHom (CategoryTheory.Limits.pullback.snd f g)

theorem IsProperAlgSpaceMap.mk {X Y : AlgSpace.{u}} {f : X.obj ⟶ Y.obj}
    (h : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ Y.obj),
      IsProperHom (CategoryTheory.Limits.pullback.snd f g)) :
    IsProperAlgSpaceMap f :=
  h

theorem IsProperAlgSpaceMap.pullback_snd {X Y : AlgSpace.{u}} {f : X.obj ⟶ Y.obj}
    (h : IsProperAlgSpaceMap f) (T : Scheme.{u}) (g : yoneda.obj T ⟶ Y.obj) :
    IsProperHom (CategoryTheory.Limits.pullback.snd f g) :=
  h T g

private theorem isProperAlgSpaceMap_of_presheaf_isProper
    {X Y : AlgSpace.{u}} {f : X.obj ⟶ Y.obj}
    (hf : MorphismProperty.presheaf @IsProper f) :
    IsProperAlgSpaceMap f := by
  intro T g
  have hP : IsProper (hf.rep.snd g) := hf.property_snd g
  have hHom : IsProperHom (yoneda.map (hf.rep.snd g)) :=
    (scheme_agreement (hf.rep.snd g)).2.2.2.2.2.2.2.2.mpr hP
  let e : pullback f g ≅ yoneda.obj (hf.rep.pullback g) := (hf.rep.isPullback g).isoPullback.symm
  have he : e.hom ≫ yoneda.map (hf.rep.snd g) = pullback.snd f g := by
    simp [e]
  exact (isProperHom_iff_of_iso e he).mpr hHom

private theorem presheaf_comp_yoneda {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    (hcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hiso : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso f → P f)
    {A B : Scheme.{u}} {F : SchemePresheaf.{u}}
    (f : A ⟶ B) (g : yoneda.obj B ⟶ F) (hf : P f) (hg : P.presheaf g) :
    P.presheaf (yoneda.map f ≫ g) := by
  have hrep : yoneda.relativelyRepresentable (yoneda.map f ≫ g) := by
    intro T h
    let Pg := hg.rep.pullback h
    let p₁ : Pg ⟶ B := hg.rep.fst' h
    let p₂ : Pg ⟶ T := hg.rep.snd h
    let Q := pullback f p₁
    refine ⟨Q, pullback.snd f p₁ ≫ p₂, yoneda.map (pullback.fst f p₁), ?_⟩
    rw [yoneda.map_comp]
    exact ((IsPullback.of_hasPullback f p₁).map yoneda).paste_vert (hg.rep.isPullback' h)
  refine MorphismProperty.relative_of_snd hrep fun T h => ?_
  let Pg := hg.rep.pullback h
  let p₁ : Pg ⟶ B := hg.rep.fst' h
  let p₂ : Pg ⟶ T := hg.rep.snd h
  let Q := pullback f p₁
  have hpb_Q : IsPullback (yoneda.map (pullback.fst f p₁))
      (yoneda.map (pullback.snd f p₁ ≫ p₂)) (yoneda.map f ≫ g) h := by
    rw [yoneda.map_comp]
    exact ((IsPullback.of_hasPullback f p₁).map yoneda).paste_vert (hg.rep.isPullback' h)
  let e : hrep.pullback h ≅ Q :=
    yoneda.preimageIso ((hrep.isPullback h).isoPullback ≪≫ hpb_Q.isoPullback.symm)
  have he : e.hom ≫ pullback.snd f p₁ ≫ p₂ = hrep.snd h := by
    apply yoneda.map_injective
    rw [yoneda.map_comp]
    have hmap : yoneda.map e.hom = ((hrep.isPullback h).isoPullback ≪≫ hpb_Q.isoPullback.symm).hom :=
      yoneda.map_preimage _
    rw [hmap]
    simp
  have hQ_P : P (pullback.snd f p₁ ≫ p₂) :=
    hcomp _ _ (P.of_isPullback (IsPullback.of_hasPullback f p₁) hf) (hg.property_snd h)
  rw [← he]
  exact hcomp e.hom _ (hiso e.hom inferInstance) hQ_P

theorem exists_compact_etale_atlas_lft {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M)) :
    ∃ (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ M.left.obj),
      MorphismProperty.presheaf @Etale a₀ ∧
      MorphismProperty.presheaf @Surjective a₀ ∧
      CompactSpace U₀ ∧
      LocallyOfFiniteType (yoneda.preimage (a₀ ≫ M.hom.hom)) := by
  obtain ⟨U₀, a₀, het, hsurj, _, hlft⟩ := exists_affine_etale_atlas_presheaf M hFT
  exact ⟨U₀, a₀, het, hsurj, inferInstance, hlft⟩

theorem isReduced_of_whole_integral_open {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤)
    (U : Scheme.{u}) (j : yoneda.obj U ⟶ M.left.obj)
    (hj : MorphismProperty.presheaf @IsOpenImmersion j) :
    AlgebraicGeometry.IsReduced U := by
  classical
  obtain ⟨M_red, ι, hι_mono, hMred_red, hMred_fac⟩ := algSpace_reduction_exists M.left
  obtain ⟨T_at, t_at, ht_et, ht_surj⟩ := W.etaleAtlas_exists
  have : AlgebraicGeometry.IsReduced T_at := W.etaleAtlases_reduced T_at t_at ht_et ht_surj
  let π_W : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M.left) :=
    (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) W.W).left
  have hlift := coarse_point_lifts_to_reduction W.W.toStack M.left π_W M_red ι hι_mono hMred_fac
    T_at t_at ht_et ht_surj
  have : ∀ T, IsIso (ι.hom.app T) := fun T => by
    rw [isIso_iff_bijective]
    refine ⟨(CategoryTheory.mono_iff_injective (ι.hom.app T)).mp inferInstance, fun m => ?_⟩
    let w : W.W.toStack.toSchPseudofunctor.obj ⟨T⟩ := ⟨⟨⟨m⟩⟩, by rw [hW_top]; trivial⟩
    obtain ⟨m', hm'⟩ := hlift T.unop w
    exact ⟨m', hm'⟩
  have hι_iso : IsIso ι.hom := NatIso.isIso_of_isIso_app ι.hom
  obtain ⟨W_red, a_red, ha_red⟩ := M_red.property.exists_etaleAtlas
  have hW_red : AlgebraicGeometry.IsReduced W_red := hMred_red ⟨W_red, a_red, ha_red⟩
  let j_red : yoneda.obj U ⟶ M_red.obj := j ≫ inv ι.hom
  have hj_red : MorphismProperty.presheaf @IsOpenImmersion j_red := by
    have : (MorphismProperty.presheaf @IsOpenImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsOpenImmersion) (F := yoneda)
    exact MorphismProperty.RespectsIso.postcomp _ (inv ι.hom) j hj
  let P := ha_red.etale.rep.pullback j_red
  let p₁ : P ⟶ W_red := ha_red.etale.rep.fst' j_red
  let p₂ : P ⟶ U := ha_red.etale.rep.snd j_red
  have : Etale p₂ := ha_red.etale.property_snd j_red
  have : Surjective p₂ := ha_red.surjective.property_snd j_red
  have : IsOpenImmersion p₁ :=
    hj_red.property a_red (yoneda.map p₂) p₁ (ha_red.etale.rep.isPullback' j_red).flip
  have : AlgebraicGeometry.IsReduced P := isReduced_of_isOpenImmersion p₁
  have : ∀ u : U, _root_.IsReduced (U.presheaf.stalk u) := by
    intro u
    obtain ⟨z, rfl⟩ := ‹Surjective p₂›.surj u
    algebraize [(p₂.stalkMap z).hom]
    have : Module.FaithfullyFlat (U.presheaf.stalk (p₂ z)) (P.presheaf.stalk z) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap p₂ z) (p₂.toLRSHom.prop z)
    exact isReduced_of_injective (p₂.stalkMap z).hom ‹RingHom.FaithfullyFlat _›.injective
  exact isReduced_of_isReduced_stalk U

/-- The scheme-level part of Chow's lemma for an integral algebraic space over a field: the
proper birational cover, before passing its morphism to associated stacks. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.algebraic_space_cover"]
theorem chowCover_algebraicSpaceCover {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤) :
    ∃ (X : Scheme.{u}) (hX_over : X.Over (Spec (.of K))),
      letI := hX_over
      AlgebraicGeometry.IsIntegral X ∧
      IsSeparated (X ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (X ↘ Spec (.of K)) ∧
      QuasiCompact (X ↘ Spec (.of K)) ∧
      let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
      ∃ (p_alg : XAlg ⟶ M),
        IsProperAlgSpaceMap (X := XAlg.left) (Y := M.left) p_alg.left.hom ∧
        (∃ (U : Scheme.{u}) (i : U ⟶ X) (j : yoneda.obj U ⟶ M.left.obj),
          Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
          (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
          yoneda.map i ≫ p_alg.left.hom = j) := by
  classical
  have hF_sep : IsSeparatedHom M.hom.hom :=
    (algebraic_space_agreement_separated M).mp hM.2.1
  obtain ⟨U₀, a₀, ha₀_et, ha₀_surj, hU₀_qc, hU₀_lft⟩ := exists_compact_etale_atlas_lft M hM.2.2
  obtain ⟨X₀, xK, p, U, i, j, hp_fK, hxK_sep, hxK_lft, hxK_qc, hp_proper,
      hi_open, hj_open, hij, hdense_U₀⟩ :=
    exists_proper_birational_scheme_cover_over_field M.left.obj M.hom.hom
      M.left.property.isSheaf
      (Functor.relativelyRepresentable.diag_iff.2
        (representableDiagonal_iff.1 M.left.property.representableDiagonal))
      hF_sep U₀ a₀ ha₀_et ha₀_surj hU₀_qc hU₀_lft
  -- Show `Points.map j ∘ schemePoint U` has dense range in `Points M.left.obj`.
  have hj_dense_sch : Dense (Set.range (fun u : U => Points.map j (schemePoint U u))) := by
    rw [dense_iff_inter_open]
    intro E hE hEne
    have ha₀_cont : Continuous (fun v : U₀ => Points.map a₀ (schemePoint U₀ v)) :=
      continuous_iff_coinduced_le.mpr
        (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ M.left.obj) =>
          TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance)
          U₀ a₀)
    let O : U₀.Opens := ⟨(fun v : U₀ => Points.map a₀ (schemePoint U₀ v)) ⁻¹' E, hE.preimage ha₀_cont⟩
    obtain ⟨e, heE⟩ := hEne
    obtain ⟨v₀, hv₀⟩ := etale_atlas_points_surjective M.left a₀ ⟨ha₀_et, ha₀_surj⟩ e
    have hOne : (O : Set U₀).Nonempty :=
      ⟨v₀, by change Points.map a₀ (schemePoint U₀ v₀) ∈ E; rwa [show Points.map a₀ (schemePoint U₀ v₀) = e from hv₀]⟩
    obtain ⟨u, v, hvO, Ω, instΩ, f₁, f₂, hEq⟩ := hdense_U₀ O hOne
    refine ⟨Points.map j (schemePoint U u), ?_, ⟨u, rfl⟩⟩
    have hpt_eq : Points.map j (schemePoint U u) = Points.map a₀ (schemePoint U₀ v) := by
      rw [schemePoint, schemePoint, Points.map_mk, Points.map_mk]
      refine Points.sound ⟨Spec (.of Ω), ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, f₁, f₂, ?_⟩
      have hnat1 := j.naturality_apply (U.fromSpecResidueField u).op (𝟙 U)
      have hnat2 := a₀.naturality_apply (U₀.fromSpecResidueField v).op (𝟙 U₀)
      have h1 : j.app (op (Spec (U.residueField u))) (U.fromSpecResidueField u) =
          M.left.obj.map (U.fromSpecResidueField u).op (yonedaEquiv j) := by
        simpa [yonedaEquiv] using hnat1
      have h2 : a₀.app (op (Spec (U₀.residueField v))) (U₀.fromSpecResidueField v) =
          M.left.obj.map (U₀.fromSpecResidueField v).op (yonedaEquiv a₀) := by
        simpa [yonedaEquiv] using hnat2
      rw [h1, h2, ← M.left.obj.map_comp_apply, ← M.left.obj.map_comp_apply, ← op_comp, ← op_comp]
      exact hEq
    rw [hpt_eq]; exact hvO
  -- Irreducibility and nonemptiness of `Points M.left.obj`, hence of `U`.
  have hW_surj : Function.Surjective W.W.pointsMap := by
    have hmem : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (StackOver.ofAlgSpace M).X.toSchPseudofunctor.obj T'),
        W.W.objects.prop T'
          (((𝟙 (StackOver.ofAlgSpace M).X :
            StackInGroupoids.Hom (StackOver.ofAlgSpace M).X (StackOver.ofAlgSpace M).X).app T').toFunctor.obj w) := by
      intro T' w; rw [hW_top]; trivial
    intro z
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
    obtain ⟨L, hL, x⟩ := a
    let ε := W.W.lift (𝟙 (StackOver.ofAlgSpace M).X) hmem
    refine ⟨Quot.mk _ ⟨L, hL, (ε.app ⟨op L⟩).toFunctor.obj x⟩,
      (StackPoints.mk_eq_quot_mk ⟨L, hL, x⟩).symm⟩
  have hM_irr : IsIrreducible (Set.univ : Set (Points M.left.obj)) :=
    chowFiberMainComponent_mainComponentIrreducible W hW_surj
  have hM_ne : Nonempty (Points M.left.obj) := ⟨hM_irr.1.some⟩
  have hM_irr_sp : IrreducibleSpace (Points M.left.obj) :=
    { isPreirreducible_univ := hM_irr.2
      toNonempty := hM_ne }
  have hj_emb : Topology.IsOpenEmbedding (fun u : U => Points.map j (schemePoint U u)) :=
    isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion j hj_open
  have hU_ne : Nonempty U := by
    obtain ⟨_, -, ⟨u, rfl⟩⟩ := hj_dense_sch.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
    exact ⟨u⟩
  have hU_irr : IrreducibleSpace U := by
    refine { toNonempty := hU_ne, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨u₁, -, hu₁s⟩ := hsn
    obtain ⟨u₂, -, hu₂t⟩ := htn
    obtain ⟨_, -, ⟨u, hus, h1⟩, ⟨u', hu't, h2⟩⟩ :=
      hM_irr.2 _ _ (hj_emb.isOpenMap s hs) (hj_emb.isOpenMap t ht)
        ⟨_, trivial, u₁, hu₁s, rfl⟩ ⟨_, trivial, u₂, hu₂t, rfl⟩
    have huu' : u = u' := hj_emb.injective (h1.trans h2.symm)
    exact ⟨u, trivial, hus, huu' ▸ hu't⟩
  have hU_red : AlgebraicGeometry.IsReduced U :=
    isReduced_of_whole_integral_open M W hW_top U j hj_open
  -- Pick a nonempty affine open `V ⊆ U` and take its scheme-theoretic closure `X := (V ⟶ X₀).image`.
  obtain ⟨u₀⟩ := hU_ne
  obtain ⟨_, ⟨V, hV_aff, rfl⟩, hu₀V, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u₀) isOpen_univ
  let Va : U.affineOpens := ⟨V, hV_aff⟩
  let v_inc : (Va.1 : Scheme.{u}) ⟶ U := Va.1.ι
  have hV_ne : Nonempty (Va.1 : Scheme.{u}) := ⟨⟨u₀, hu₀V⟩⟩
  have hV_aff' : IsAffine (Va.1 : Scheme.{u}) := Va.2
  have hV_red : AlgebraicGeometry.IsReduced (Va.1 : Scheme.{u}) := inferInstance
  have hV_irr : IrreducibleSpace (Va.1 : Scheme.{u}) := by
    refine { toNonempty := hV_ne, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨v₁, -, hv₁s⟩ := hsn
    obtain ⟨v₂, -, hv₂t⟩ := htn
    obtain ⟨_, -, ⟨v, hvs, h1⟩, ⟨v', hv't, h2⟩⟩ :=
      hU_irr.isPreirreducible_univ _ _ (v_inc.isOpenEmbedding.isOpenMap s hs)
        (v_inc.isOpenEmbedding.isOpenMap t ht)
        ⟨_, trivial, v₁, hv₁s, rfl⟩ ⟨_, trivial, v₂, hv₂t, rfl⟩
    have hvv' : v = v' := v_inc.isOpenEmbedding.injective (h1.trans h2.symm)
    exact ⟨v, trivial, hvs, hvv' ▸ hv't⟩
  let f_V : (Va.1 : Scheme.{u}) ⟶ X₀ := v_inc ≫ i
  have hf_V_open : IsOpenImmersion f_V := inferInstance
  have hf_V_imm : IsImmersion f_V := inferInstance
  have hX₀_qs : QuasiSeparatedSpace X₀ := by
    have : QuasiSeparated xK := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated xK
  have hf_V_qc : QuasiCompact f_V := quasiCompact_of_compactSpace f_V
  -- Set `X := f_V.image`.
  let X : Scheme.{u} := f_V.image
  let hX_over : X.Over (Spec (.of K)) := ⟨f_V.imageι ≫ xK⟩
  let := hX_over
  have hX_red : AlgebraicGeometry.IsReduced X := (AlgebraicGeometry.Scheme.Hom.isReduced_image f_V)
  have htoImage_dense : DenseRange f_V.toImage := (inferInstance : IsDominant f_V.toImage).denseRange
  have hX_irr : IrreducibleSpace X := by
    refine { toNonempty := ⟨f_V.toImage (Classical.choice hV_ne)⟩, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨_, hs_mem, ⟨v₁, rfl⟩⟩ := htoImage_dense.inter_open_nonempty s hs (by simpa using hsn)
    obtain ⟨_, ht_mem, ⟨v₂, rfl⟩⟩ := htoImage_dense.inter_open_nonempty t ht (by simpa using htn)
    obtain ⟨v, -, hvs, hvt⟩ := hV_irr.isPreirreducible_univ _ _
      (hs.preimage f_V.toImage.continuous) (ht.preimage f_V.toImage.continuous)
      ⟨v₁, trivial, hs_mem⟩ ⟨v₂, trivial, ht_mem⟩
    exact ⟨f_V.toImage v, trivial, hvs, hvt⟩
  have hX_int : AlgebraicGeometry.IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hX_sep : IsSeparated (X ↘ Spec (.of K)) := by
    change IsSeparated (f_V.imageι ≫ xK); infer_instance
  have hX_lft : LocallyOfFiniteType (X ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (f_V.imageι ≫ xK); infer_instance
  have hX_qc : QuasiCompact (X ↘ Spec (.of K)) := by
    change QuasiCompact (f_V.imageι ≫ xK); infer_instance
  let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
  let p_mor : XAlg.left ⟶ M.left := ObjectProperty.homMk (yoneda.map f_V.imageι ≫ p)
  have hp_w : p_mor ≫ M.hom = XAlg.hom := by
    apply ObjectProperty.hom_ext
    change (yoneda.map f_V.imageι ≫ p) ≫ M.hom.hom = yoneda.map (f_V.imageι ≫ xK)
    rw [Category.assoc, yoneda.map_comp]
    exact congrArg (yoneda.map f_V.imageι ≫ ·) hp_fK
  let p_alg : XAlg ⟶ M := Over.homMk p_mor hp_w
  have hp_alg_proper : IsProperAlgSpaceMap (X := XAlg.left) (Y := M.left) p_alg.left.hom :=
    isProperAlgSpaceMap_of_presheaf_isProper
      (presheaf_comp_yoneda
        (fun _ _ h₁ h₂ => by have := h₁; have := h₂; infer_instance)
        (fun _ h => by have := h; infer_instance)
        f_V.imageι p inferInstance hp_proper)
  let j_V : yoneda.obj (Va.1 : Scheme.{u}) ⟶ M.left.obj := yoneda.map v_inc ≫ j
  have hj_V_open : (@IsOpenImmersion).presheaf j_V :=
    presheaf_comp_yoneda
      (fun _ _ h₁ h₂ => by have := h₁; have := h₂; infer_instance)
      (fun _ h => by have := h; infer_instance)
      v_inc j inferInstance hj_open
  have hj_V_dense : DenseRange (Points.map j_V) := by
    have hv_open_emb : Topology.IsOpenEmbedding (fun v : (Va.1 : Scheme.{u}) =>
        Points.map j_V (schemePoint (Va.1 : Scheme.{u}) v)) :=
      isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion j_V hj_V_open
    have hrange_ne : (Set.range (fun v : (Va.1 : Scheme.{u}) =>
        Points.map j_V (schemePoint (Va.1 : Scheme.{u}) v))).Nonempty :=
      ⟨_, ⟨Classical.choice hV_ne, rfl⟩⟩
    have hdense_sch : Dense (Set.range (fun v : (Va.1 : Scheme.{u}) =>
        Points.map j_V (schemePoint (Va.1 : Scheme.{u}) v))) := by
      rw [dense_iff_inter_open]
      intro W hW hWne
      simpa using hM_irr_sp.isPreirreducible_univ W _ hW hv_open_emb.isOpen_range
        (by simpa using hWne) (by simpa using hrange_ne)
    exact hdense_sch.mono (by rintro _ ⟨v, rfl⟩; exact ⟨schemePoint _ v, rfl⟩)
  have hcomp : yoneda.map f_V.toImage ≫ p_alg.left.hom = j_V := by
    change yoneda.map f_V.toImage ≫ yoneda.map f_V.imageι ≫ p = yoneda.map v_inc ≫ j
    rw [← Category.assoc, ← yoneda.map_comp, f_V.toImage_imageι]
    dsimp only [f_V]
    rw [yoneda.map_comp, Category.assoc, hij]
  exact ⟨X, hX_over, hX_int, hX_sep, hX_lft, hX_qc, p_alg, hp_alg_proper,
    Va.1, f_V.toImage, j_V, hV_ne, inferInstance, htoImage_dense, hj_V_open, hj_V_dense, hcomp⟩

end HodgeAtoms.Stack

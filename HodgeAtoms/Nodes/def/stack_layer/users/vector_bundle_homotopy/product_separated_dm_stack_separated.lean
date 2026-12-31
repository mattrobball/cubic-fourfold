module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.algspace_closed_immersion_points_homeomorph_image
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Limits

/-!
# The diagonal of a 2-fibre product of separated stacks is proper
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-! ### General closure lemmas for `IsProperHom` -/

private lemma mono_of_closedImmersion {F G : SchemePresheaf.{u}} (f : F ⟶ G)
    (hf : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f) : Mono f := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  have hu : (yonedaEquiv.symm x : yoneda.obj d.unop ⟶ F) ≫ f =
      (yonedaEquiv.symm y : yoneda.obj d.unop ⟶ F) ≫ f := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
  have : AlgebraicGeometry.IsClosedImmersion (hf.rep.snd (yonedaEquiv.symm x ≫ f)) :=
    hf.property_snd _
  have : Mono (hf.rep.snd (yonedaEquiv.symm x ≫ f)) :=
    SurjectiveOnStalks.mono_of_injective
      (hf.rep.snd _).isClosedEmbedding.isEmbedding.injective
  have hi1 : (yonedaEquiv.symm x : yoneda.obj d.unop ⟶ F) ≫ f =
      yoneda.map (𝟙 d.unop) ≫ (yonedaEquiv.symm x ≫ f) := by simp
  have hi2 : (yonedaEquiv.symm y : yoneda.obj d.unop ⟶ F) ≫ f =
      yoneda.map (𝟙 d.unop) ≫ (yonedaEquiv.symm x ≫ f) := by rw [← hu]; simp
  let c₁ := hf.rep.lift (yonedaEquiv.symm x) (𝟙 d.unop) hi1
  let c₂ := hf.rep.lift (yonedaEquiv.symm y) (𝟙 d.unop) hi2
  have hc : c₁ = c₂ := (cancel_mono (hf.rep.snd _)).1
    ((hf.rep.lift_snd _ _ hi1).trans (hf.rep.lift_snd _ _ hi2).symm)
  have hxy' : (yonedaEquiv.symm x : yoneda.obj d.unop ⟶ F) = yonedaEquiv.symm y := by
    rw [← hf.rep.lift_fst (yonedaEquiv.symm x) (𝟙 d.unop) hi1,
      ← hf.rep.lift_fst (yonedaEquiv.symm y) (𝟙 d.unop) hi2]
    exact congrArg (fun k => yoneda.map k ≫ hf.rep.fst _) hc
  exact yonedaEquiv.symm.injective hxy'

private lemma isClosedMap_of_closedImmersion {F G : SchemePresheaf.{u}} (f : F ⟶ G)
    (hf : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f) :
    IsClosedMap (Points.map f) := by
  obtain ⟨e, he⟩ := closedImmersionPoints_homeomorphRange f hf
  have hInj : Function.Injective (Points.map f) := fun z₁ z₂ h =>
    e.injective (Subtype.ext ((he z₁).trans (h.trans (he z₂).symm)))
  have hGen : ∀ (P : SchemePresheaf.{u}) (Z : Scheme.{u})
      (u : yoneda.obj Z ⟶ P), Continuous (fun z => Points.map u (schemePoint Z z)) :=
    fun _ Z u => continuous_iSup_rng (i := Z) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
  intro C hC
  rw [Points.instTopologicalSpace, isClosed_iSup_iff]
  intro V
  rw [isClosed_iSup_iff]
  intro v
  rw [isClosed_coinduced]
  have hEq : (fun y => Points.map v (schemePoint V y)) ⁻¹' (Points.map f '' C) =
      hf.rep.snd v '' ((fun z => Points.map (hf.rep.fst v)
        (schemePoint (hf.rep.pullback v) z)) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨p, hpC, hpEq⟩
      obtain ⟨pf, rfl⟩ := Points.exists_rep p
      obtain ⟨L, hL, i, k, hlk⟩ := (points_mk_eq_iff
        (a := ⟨pf.S, pf.isSpecOfField, f.app _ pf.x⟩)
        (b := ⟨Spec (V.residueField y), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          v.app _ (V.fromSpecResidueField y)⟩)).1
        (by simpa only [schemePoint_eq, Points.map_mk] using hpEq)
      have hnat : (yonedaEquiv.symm (F.map i.op pf.x) : yoneda.obj L ⟶ F) ≫ f =
          yoneda.map (k ≫ V.fromSpecResidueField y) ≫ v := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
        exact (f.naturality_apply i.op pf.x).trans
          (hlk.trans (v.naturality_apply k.op (V.fromSpecResidueField y)).symm)
      obtain ⟨t⟩ := (isSpecOfField_subsingleton hL).2
      let liftMap : L ⟶ hf.rep.pullback v :=
        hf.rep.lift (yonedaEquiv.symm (F.map i.op pf.x)) (k ≫ V.fromSpecResidueField y) hnat
      have hlift_snd : liftMap ≫ hf.rep.snd v = k ≫ V.fromSpecResidueField y :=
        hf.rep.lift_snd _ _ hnat
      have hz_img : hf.rep.snd v (liftMap t) = y := by
        rw [← Scheme.Hom.comp_apply, hlift_snd, Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply y (k t)
      refine ⟨liftMap t, ?_, hz_img⟩
      have hComp : Points.map f (Points.map (hf.rep.fst v)
            (schemePoint (hf.rep.pullback v) (liftMap t))) =
          Points.map v (schemePoint V y) := by
        rw [← pointsMap_comp, hf.rep.w v, pointsMap_comp, schemePoint_map, hz_img]
      have hEqZ : Points.map (hf.rep.fst v) (schemePoint (hf.rep.pullback v) (liftMap t)) =
          Points.mk pf := hInj (hComp.trans hpEq.symm)
      simpa only [Set.mem_preimage, hEqZ] using hpC
    · rintro ⟨z, hzC, rfl⟩
      refine ⟨Points.map (hf.rep.fst v) (schemePoint (hf.rep.pullback v) z), hzC, ?_⟩
      rw [← pointsMap_comp, hf.rep.w v, pointsMap_comp, schemePoint_map]
  rw [hEq]
  have : AlgebraicGeometry.IsClosedImmersion (hf.rep.snd v) := hf.property_snd v
  exact (hf.rep.snd v).isClosedEmbedding.isClosedMap _
    (hC.preimage (hGen F (hf.rep.pullback v) (hf.rep.fst v)))

private lemma isClosedMap_pullback_snd {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T) (hq₁ : IsUniversallyClosedHom q₁) :
    IsClosedMap (Points.map (pullback.snd q₁ q₂)) := by
  intro C hC
  rw [Points.instTopologicalSpace, isClosed_iSup_iff]
  intro W
  rw [isClosed_iSup_iff]
  intro w
  rw [isClosed_coinduced]
  let s : W ⟶ T := yoneda.preimage (w ≫ q₂)
  have hs : yoneda.map s = w ≫ q₂ := yoneda.map_preimage (w ≫ q₂)
  let g₁ : pullback q₁ (yoneda.map s) ⟶ pullback q₁ q₂ :=
    pullback.lift (pullback.fst q₁ (yoneda.map s)) (pullback.snd q₁ (yoneda.map s) ≫ w)
      (by rw [Category.assoc, ← hs, pullback.condition])
  let g₂ : pullback q₁ (yoneda.map s) ⟶ yoneda.obj W := pullback.snd q₁ (yoneda.map s)
  have hEq : (fun y : W => Points.map w (schemePoint W y)) ⁻¹'
        (Points.map (pullback.snd q₁ q₂) '' C) =
      schemePoint W ⁻¹' (Points.map g₂ '' (Points.map g₁ ⁻¹' C)) := by
    ext y
    constructor
    · rintro ⟨z, hzC, hzy⟩
      obtain ⟨zf, rfl⟩ := Points.exists_rep z
      obtain ⟨L, hL, i, k, hlk⟩ := (points_mk_eq_iff
        (a := ⟨zf.S, zf.isSpecOfField, (pullback.snd q₁ q₂).app _ zf.x⟩)
        (b := ⟨Spec (W.residueField y), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          w.app _ (W.fromSpecResidueField y)⟩)).1
        (by simpa only [schemePoint_eq, Points.map_mk] using hzy)
      let a₁ : yoneda.obj L ⟶ A₁ := yonedaEquiv.symm (A₁.map i.op ((pullback.fst q₁ q₂).app _ zf.x))
      let lW : L ⟶ W := k ≫ W.fromSpecResidueField y
      have hlW_w : yoneda.map lW ≫ w =
          yoneda.map i ≫ yonedaEquiv.symm zf.x ≫ pullback.snd q₁ q₂ := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        have h1 : w.app (op L) lW = A₂.map k.op (w.app _ (W.fromSpecResidueField y)) :=
          w.naturality_apply k.op (W.fromSpecResidueField y)
        have h2 : (yonedaEquiv.symm zf.x ≫ pullback.snd q₁ q₂).app (op L) i =
            A₂.map i.op ((pullback.snd q₁ q₂).app _ zf.x) := by
          change (pullback.snd q₁ q₂).app (op L) ((pullback q₁ q₂).map i.op zf.x) = _
          exact (pullback.snd q₁ q₂).naturality_apply i.op zf.x
        exact h1.trans (hlk.symm.trans h2.symm)
      have ha₁_eq : a₁ = yoneda.map i ≫ yonedaEquiv.symm zf.x ≫ pullback.fst q₁ q₂ := by
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        change A₁.map i.op ((pullback.fst q₁ q₂).app _ zf.x) =
          (pullback.fst q₁ q₂).app (op L) ((pullback q₁ q₂).map i.op zf.x)
        exact ((pullback.fst q₁ q₂).naturality_apply i.op zf.x).symm
      have hcond : a₁ ≫ q₁ = yoneda.map lW ≫ yoneda.map s := by
        rw [hs, ← Category.assoc, hlW_w, ha₁_eq, Category.assoc, Category.assoc, Category.assoc,
          pullback.condition, Category.assoc]
      let u : yoneda.obj L ⟶ pullback q₁ (yoneda.map s) := pullback.lift a₁ (yoneda.map lW) hcond
      let p : Points (pullback q₁ (yoneda.map s)) := Points.mk ⟨L, hL, yonedaEquiv u⟩
      refine ⟨p, ?_, ?_⟩
      · have hg₁p : Points.map g₁ p = Points.mk zf := by
          have hu_g₁ : u ≫ g₁ = yoneda.map i ≫ yonedaEquiv.symm zf.x := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ha₁_eq, Category.assoc]
            · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hlW_w,
                Category.assoc]
          have hval : g₁.app (op L) (yonedaEquiv u) = (pullback q₁ q₂).map i.op zf.x := by
            have h := congrArg yonedaEquiv hu_g₁
            rw [yonedaEquiv_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply] at h
            exact h
          simp only [p, Points.map_mk]
          exact Points.sound ⟨L, hL, 𝟙 L, i, by simpa using hval⟩
        simpa only [Set.mem_preimage, hg₁p] using hzC
      · have hval : g₂.app (op L) (yonedaEquiv u) = lW := by
          have h := congrArg yonedaEquiv (pullback.lift_snd a₁ (yoneda.map lW) hcond)
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
          exact h
        simp only [p, Points.map_mk, schemePoint_eq]
        exact Points.sound ⟨L, hL, 𝟙 L, k, by
          simpa [lW] using hval⟩
    · rintro ⟨p, hp, hpy⟩
      refine ⟨Points.map g₁ p, hp, ?_⟩
      rw [← pointsMap_comp, pullback.lift_snd, pointsMap_comp, hpy]
  rw [hEq]
  have hCont_sp : Continuous (schemePoint W) := by
    have h : Continuous (fun y : W => Points.map (𝟙 (yoneda.obj W)) (schemePoint W y)) :=
      continuous_iSup_rng (i := W) (continuous_iSup_rng (i := 𝟙 (yoneda.obj W))
        continuous_coinduced_rng)
    simpa [pointsMap_id] using h
  exact (hq₁ W s _ (hC.preimage (pointsMap_continuous g₁))).preimage hCont_sp

private lemma isProperHom_of_closedImmersion_comp {E P : SchemePresheaf.{u}} {T : Scheme.{u}}
    (j : E ⟶ P) (q : P ⟶ yoneda.obj T)
    (hj : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion j)
    (hq : IsProperHom q) : IsProperHom (j ≫ q) := by
  have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_respectsIso _
  have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.IsClosedImmersion.{u} :=
    ⟨fun _ _ hf hg => by
      have : AlgebraicGeometry.IsClosedImmersion _ := hf
      have : AlgebraicGeometry.IsClosedImmersion _ := hg
      exact inferInstanceAs (AlgebraicGeometry.IsClosedImmersion _)⟩
  have : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderComposition _
  -- 1. IsSeparatedHom (j ≫ q)
  have hsep : IsSeparatedHom (j ≫ q) := by
    unfold IsSeparatedHom
    have hjMono : Mono j := mono_of_closedImmersion j hj
    let jj : pullback (j ≫ q) (j ≫ q) ⟶ pullback q q :=
      pullback.map (j ≫ q) (j ≫ q) q q j j (𝟙 _) (by simp) (by simp)
    have hpb : IsPullback (pullback.diagonal (j ≫ q)) j jj (pullback.diagonal q) := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk (pullback.diagonal (j ≫ q)) j
          (by apply pullback.hom_ext <;> simp [jj, pullback.map])) fun c => ?_)
      have h1 : c.fst ≫ pullback.fst (j ≫ q) (j ≫ q) ≫ j = c.snd := by
        have := congrArg (· ≫ pullback.fst q q) c.condition
        simpa [jj, pullback.map] using this
      have h2 : c.fst ≫ pullback.snd (j ≫ q) (j ≫ q) ≫ j = c.snd := by
        have := congrArg (· ≫ pullback.snd q q) c.condition
        simpa [jj, pullback.map] using this
      refine ⟨c.fst ≫ pullback.fst (j ≫ q) (j ≫ q), ?_, ?_, ?_⟩
      · apply pullback.hom_ext
        · simp
        · simp only [PullbackCone.mk_fst, Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact (cancel_mono j).1 (by rw [Category.assoc, h1, ← h2, Category.assoc])
      · simpa [Category.assoc] using h1
      · intro m hm₁ _
        have := congrArg (· ≫ pullback.fst (j ≫ q) (j ≫ q)) hm₁
        simpa [Category.assoc] using this
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hq.1
  -- 2. IsQuasiCompactHom (j ≫ q)
  have hqc : IsQuasiCompactHom (j ≫ q) := by
    intro V hV s
    let pbMap : pullback (j ≫ q) (yoneda.map s) ⟶ pullback q (yoneda.map s) :=
      pullback.map (j ≫ q) (yoneda.map s) q (yoneda.map s) j (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpb : IsPullback pbMap (pullback.fst (j ≫ q) (yoneda.map s))
        (pullback.fst q (yoneda.map s)) j := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk pbMap (pullback.fst (j ≫ q) (yoneda.map s))
          (by simp [pbMap, pullback.map])) fun c => ?_)
      refine ⟨pullback.lift c.snd (c.fst ≫ pullback.snd q (yoneda.map s)) ?_, ?_, ?_, ?_⟩
      · rw [← Category.assoc, ← c.condition, Category.assoc, pullback.condition, Category.assoc]
      · apply pullback.hom_ext <;> simp [pbMap, pullback.map, c.condition]
      · simp
      · intro m hm₁ hm₂
        dsimp only [PullbackCone.mk_pt] at m ⊢
        apply pullback.hom_ext
        · simpa using hm₂
        · have := congrArg (· ≫ pullback.snd q (yoneda.map s)) hm₁
          simpa [pbMap, pullback.map, Category.assoc] using this
    have hpb_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion pbMap :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hj
    obtain ⟨e, he⟩ := closedImmersionPoints_homeomorphRange pbMap hpb_cl
    have hClosedRange : IsClosed (Set.range (Points.map pbMap)) := by
      simpa using isClosedMap_of_closedImmersion pbMap hpb_cl Set.univ isClosed_univ
    have : CompactSpace (Points (pullback q (yoneda.map s))) := hq.2.1.1 V hV s
    have : CompactSpace (Set.range (Points.map pbMap)) := isCompact_iff_compactSpace.1
      hClosedRange.isCompact
    exact Homeomorph.compactSpace e.symm
  -- 3. HoldsViaSome @LocallyOfFiniteType (j ≫ q)
  have hlft : HoldsViaSome @LocallyOfFiniteType (j ≫ q) := by
    obtain ⟨π, hπ⟩ := hq.2.1.2
    let Z : Scheme.{u} := hj.rep.pullback π.a
    let fZ : yoneda.obj Z ⟶ E := hj.rep.fst π.a
    let gZ : Z ⟶ π.U := hj.rep.snd π.a
    have hpb : IsPullback fZ (yoneda.map gZ) j π.a := hj.rep.isPullback π.a
    have : MorphismProperty.RespectsIso @Etale.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.RespectsIso @Surjective.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Etale.{u}) :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Surjective.{u}) :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have hfZ_atlas : EtaleAtlas fZ :=
      ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip π.isEtaleAtlas.etale,
       MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip π.isEtaleAtlas.surjective⟩
    refine ⟨⟨Z, fZ, hfZ_atlas⟩, ?_⟩
    have : AlgebraicGeometry.IsClosedImmersion gZ := hj.property_snd π.a
    have : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) := hπ
    have hpre : yoneda.preimage (fZ ≫ j ≫ q) = gZ ≫ yoneda.preimage (π.a ≫ q) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage, ← Category.assoc,
        ← Category.assoc, hj.rep.w π.a]
    rw [hpre]
    infer_instance
  -- 4. IsUniversallyClosedHom (j ≫ q)
  have huc : IsUniversallyClosedHom (j ≫ q) := by
    intro T' s
    let pbMap : pullback (j ≫ q) (yoneda.map s) ⟶ pullback q (yoneda.map s) :=
      pullback.map (j ≫ q) (yoneda.map s) q (yoneda.map s) j (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpb : IsPullback pbMap (pullback.fst (j ≫ q) (yoneda.map s))
        (pullback.fst q (yoneda.map s)) j := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk pbMap (pullback.fst (j ≫ q) (yoneda.map s))
          (by simp [pbMap, pullback.map])) fun c => ?_)
      refine ⟨pullback.lift c.snd (c.fst ≫ pullback.snd q (yoneda.map s)) ?_, ?_, ?_, ?_⟩
      · rw [← Category.assoc, ← c.condition, Category.assoc, pullback.condition, Category.assoc]
      · apply pullback.hom_ext <;> simp [pbMap, pullback.map, c.condition]
      · simp
      · intro m hm₁ hm₂
        dsimp only [PullbackCone.mk_pt] at m ⊢
        apply pullback.hom_ext
        · simpa using hm₂
        · have := congrArg (· ≫ pullback.snd q (yoneda.map s)) hm₁
          simpa [pbMap, pullback.map, Category.assoc] using this
    have hpb_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion pbMap :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hj
    have hcomp : Points.map (pullback.snd (j ≫ q) (yoneda.map s)) =
        Points.map (pullback.snd q (yoneda.map s)) ∘ Points.map pbMap := by
      funext x
      rw [Function.comp_apply, ← pointsMap_comp]
      simp [pbMap, pullback.map]
    rw [hcomp]
    exact (hq.2.2 T' s).comp (isClosedMap_of_closedImmersion pbMap hpb_cl)
  exact ⟨hsep, ⟨⟨hqc, hlft⟩, huc⟩⟩

lemma isSeparatedHom_pullback {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T)
    (hq₁ : IsSeparatedHom q₁) (hq₂ : IsSeparatedHom q₂) :
    IsSeparatedHom (pullback.fst q₁ q₂ ≫ q₁) := by
  let P := pullback q₁ q₂
  let q₁₂ : P ⟶ yoneda.obj T := pullback.fst q₁ q₂ ≫ q₁
  have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_respectsIso _
  have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.IsClosedImmersion.{u} :=
    ⟨fun _ _ hf hg => by
      have : AlgebraicGeometry.IsClosedImmersion _ := hf
      have : AlgebraicGeometry.IsClosedImmersion _ := hg
      exact inferInstanceAs (AlgebraicGeometry.IsClosedImmersion _)⟩
  have : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderComposition _
  unfold IsSeparatedHom
  let M := pullback (pullback.fst q₁ q₁ ≫ q₁) q₂
  let f₁ : P ⟶ M := pullback.lift (pullback.fst q₁ q₂ ≫ pullback.diagonal q₁)
    (pullback.snd q₁ q₂) (by simp [pullback.condition])
  let f₂ : M ⟶ pullback q₁₂ q₁₂ :=
    pullback.lift
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst q₁ q₁) (pullback.snd _ _)
        (by simpa [Category.assoc] using pullback.condition (f := pullback.fst q₁ q₁ ≫ q₁) (g := q₂)))
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd q₁ q₁) (pullback.snd _ _)
        (by
          rw [Category.assoc, ← pullback.condition (f := q₁) (g := q₁), ← Category.assoc]
          exact pullback.condition (f := pullback.fst q₁ q₁ ≫ q₁) (g := q₂)))
      (by
        change pullback.lift _ _ _ ≫ pullback.fst q₁ q₂ ≫ q₁ =
          pullback.lift _ _ _ ≫ pullback.fst q₁ q₂ ≫ q₁
        rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Category.assoc]
        exact congrArg (pullback.fst (pullback.fst q₁ q₁ ≫ q₁) q₂ ≫ ·)
          (pullback.condition (f := q₁) (g := q₁)))
  have hfac : pullback.diagonal q₁₂ = f₁ ≫ f₂ := by
    apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [f₁, f₂]
  have hf₁_pb : IsPullback f₁ (pullback.fst q₁ q₂) (pullback.fst (pullback.fst q₁ q₁ ≫ q₁) q₂)
      (pullback.diagonal q₁) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk f₁ (pullback.fst q₁ q₂) (by simp [f₁])) fun c => ?_)
    refine ⟨pullback.lift c.snd (c.fst ≫ pullback.snd _ _) ?_, ?_, ?_, ?_⟩
    · calc c.snd ≫ q₁
          = (c.snd ≫ pullback.diagonal q₁) ≫ pullback.fst q₁ q₁ ≫ q₁ := by simp
        _ = (c.fst ≫ pullback.fst (pullback.fst q₁ q₁ ≫ q₁) q₂) ≫ pullback.fst q₁ q₁ ≫ q₁ := by
            rw [c.condition]
        _ = c.fst ≫ pullback.snd (pullback.fst q₁ q₁ ≫ q₁) q₂ ≫ q₂ := by
            rw [Category.assoc]
            exact congrArg (c.fst ≫ ·)
              (pullback.condition (f := pullback.fst q₁ q₁ ≫ q₁) (g := q₂))
    · apply pullback.hom_ext <;> simp [f₁, c.condition]
    · simp
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt] at m ⊢
      apply pullback.hom_ext
      · simpa using hm₂
      · have := congrArg (· ≫ pullback.snd (pullback.fst q₁ q₁ ≫ q₁) q₂) hm₁
        simpa [f₁] using this
  have hf₂_pb : IsPullback f₂ (pullback.snd (pullback.fst q₁ q₁ ≫ q₁) q₂)
      (pullback.lift (pullback.fst q₁₂ q₁₂ ≫ pullback.snd q₁ q₂)
        (pullback.snd q₁₂ q₁₂ ≫ pullback.snd q₁ q₂)
        (by
          rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition]))
      (pullback.diagonal q₂) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk f₂ (pullback.snd (pullback.fst q₁ q₁ ≫ q₁) q₂)
        (by apply pullback.hom_ext <;> simp [f₂])) fun c => ?_)
    have hc1 := congrArg (· ≫ pullback.fst q₂ q₂) c.condition
    have hc2 := congrArg (· ≫ pullback.snd q₂ q₂) c.condition
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id] at hc1 hc2
    refine ⟨pullback.lift
      (pullback.lift (c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ pullback.fst q₁ q₂)
        (c.fst ≫ pullback.snd q₁₂ q₁₂ ≫ pullback.fst q₁ q₂)
        (by
          simpa [q₁₂, Category.assoc] using
            congrArg (c.fst ≫ ·) (pullback.condition (f := q₁₂) (g := q₁₂))))
      c.snd
      (by
        calc (pullback.lift (c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ pullback.fst q₁ q₂)
                (c.fst ≫ pullback.snd q₁₂ q₁₂ ≫ pullback.fst q₁ q₂) _) ≫
              pullback.fst q₁ q₁ ≫ q₁
            = ((pullback.lift _ _ _) ≫ pullback.fst q₁ q₁) ≫ q₁ := (Category.assoc _ _ _).symm
          _ = (c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ pullback.fst q₁ q₂) ≫ q₁ := by
              rw [pullback.lift_fst]
          _ = c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ (pullback.fst q₁ q₂ ≫ q₁) := by
              simp only [Category.assoc]
          _ = c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ (pullback.snd q₁ q₂ ≫ q₂) :=
              congrArg (c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ ·) (pullback.condition (f := q₁) (g := q₂))
          _ = (c.fst ≫ pullback.fst q₁₂ q₁₂ ≫ pullback.snd q₁ q₂) ≫ q₂ := by
              simp only [Category.assoc]
          _ = c.snd ≫ q₂ := by rw [hc1]),
      ?_, ?_, ?_⟩
    · apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [f₂, hc1, hc2]
    · simp
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt] at m ⊢
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have := congrArg (· ≫ pullback.fst q₁₂ q₁₂ ≫ pullback.fst q₁ q₂) hm₁
          simpa [f₂, Category.assoc] using this
        · have := congrArg (· ≫ pullback.snd q₁₂ q₁₂ ≫ pullback.fst q₁ q₂) hm₁
          simpa [f₂, Category.assoc] using this
      · simpa using hm₂
  have hf₁_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hf₁_pb.flip hq₁
  have hf₂_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hf₂_pb.flip hq₂
  rw [hfac]
  exact MorphismProperty.comp_mem _ f₁ f₂ hf₁_cl hf₂_cl

private lemma isUniversallyClosedHom_pullback {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T)
    (hq₁ : IsUniversallyClosedHom q₁) (hq₂ : IsUniversallyClosedHom q₂) :
    IsUniversallyClosedHom (pullback.fst q₁ q₂ ≫ q₁) := by
  let P := pullback q₁ q₂
  let q₁₂ : P ⟶ yoneda.obj T := pullback.fst q₁ q₂ ≫ q₁
  intro T' s
  let P' := pullback (pullback.snd q₁ (yoneda.map s)) (pullback.snd q₂ (yoneda.map s))
  let e : pullback q₁₂ (yoneda.map s) ≅ P' :=
    { hom := pullback.lift
        (pullback.lift (pullback.fst q₁₂ (yoneda.map s) ≫ pullback.fst q₁ q₂)
          (pullback.snd q₁₂ (yoneda.map s))
          (by simpa [q₁₂, Category.assoc] using pullback.condition (f := q₁₂) (g := yoneda.map s)))
        (pullback.lift (pullback.fst q₁₂ (yoneda.map s) ≫ pullback.snd q₁ q₂)
          (pullback.snd q₁₂ (yoneda.map s))
          (by
            rw [Category.assoc, ← pullback.condition (f := q₁) (g := q₂), ← Category.assoc]
            exact pullback.condition (f := q₁₂) (g := yoneda.map s)))
        (by simp)
      inv := pullback.lift
        (pullback.lift (pullback.fst _ _ ≫ pullback.fst q₁ (yoneda.map s))
          (pullback.snd _ _ ≫ pullback.fst q₂ (yoneda.map s))
          (by
            rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
              ← Category.assoc, ← Category.assoc,
              pullback.condition (f := pullback.snd q₁ (yoneda.map s))]))
        (pullback.snd _ _ ≫ pullback.snd q₂ (yoneda.map s))
        (by
          simp only [q₁₂, ← Category.assoc, pullback.lift_fst]
          rw [Category.assoc, pullback.condition, ← Category.assoc,
            pullback.condition (f := pullback.snd q₁ (yoneda.map s)), Category.assoc])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;> simp
        · simp
      inv_hom_id := by
        apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp
        rw [pullback.condition] }
  have hcomp : Points.map (pullback.snd q₁₂ (yoneda.map s)) =
      Points.map (pullback.snd q₂ (yoneda.map s)) ∘
        Points.map (pullback.snd (pullback.snd q₁ (yoneda.map s))
          (pullback.snd q₂ (yoneda.map s))) ∘
        Points.map e.hom := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← pointsMap_comp, ← pointsMap_comp]
    have h : e.hom ≫ pullback.snd _ _ ≫ pullback.snd q₂ (yoneda.map s) =
        pullback.snd q₁₂ (yoneda.map s) := by simp [e, ← Category.assoc]
    rw [h]
  have hq₁' : IsUniversallyClosedHom (pullback.snd q₁ (yoneda.map s)) := by
    intro T'' t
    let pbIso : pullback (pullback.snd q₁ (yoneda.map s)) (yoneda.map t) ≅
        pullback q₁ (yoneda.map (t ≫ s)) :=
      { hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst q₁ (yoneda.map s))
          (pullback.snd _ _)
          (by rw [Functor.map_comp, Category.assoc, pullback.condition, ← Category.assoc,
            pullback.condition, Category.assoc])
        inv := pullback.lift
          (pullback.lift (pullback.fst q₁ (yoneda.map (t ≫ s)))
            (pullback.snd q₁ (yoneda.map (t ≫ s)) ≫ yoneda.map t)
            (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]))
          (pullback.snd q₁ (yoneda.map (t ≫ s)))
          (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [pullback.condition]
          · simp
        inv_hom_id := by
          apply pullback.hom_ext <;> simp }
    have hmap : Points.map (pullback.snd (pullback.snd q₁ (yoneda.map s)) (yoneda.map t)) =
        Points.map (pullback.snd q₁ (yoneda.map (t ≫ s))) ∘ Points.map pbIso.hom := by
      funext x
      rw [Function.comp_apply, ← pointsMap_comp]
      have : pbIso.hom ≫ pullback.snd q₁ (yoneda.map (t ≫ s)) =
          pullback.snd (pullback.snd q₁ (yoneda.map s)) (yoneda.map t) := by simp [pbIso]
      rw [this]
    rw [hmap]
    exact (hq₁ T'' (t ≫ s)).comp (@isClosedMap_points_of_iso _ _ pbIso.hom (Iso.isIso_hom pbIso))
  rw [hcomp]
  exact (hq₂ T' s).comp
    ((isClosedMap_pullback_snd _ _ hq₁').comp (@isClosedMap_points_of_iso _ _ e.hom (Iso.isIso_hom e)))

private lemma yoneda_map_eq_of_points_eq {A Z : SchemePresheaf.{u}} {W S₁ S₂ L : Scheme.{u}}
    (wA : yoneda.obj W ⟶ A) (f : Z ⟶ A) (xW : S₁ ⟶ W) (xZ : Z.obj (op S₂))
    (i : L ⟶ S₁) (k : L ⟶ S₂)
    (hlk : A.map i.op (wA.app (op S₁) xW) = A.map k.op (f.app (op S₂) xZ)) :
    yoneda.map (i ≫ xW) ≫ wA = yoneda.map k ≫ yonedaEquiv.symm xZ ≫ f := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← Category.assoc, yonedaEquiv_comp,
    ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  change wA.app (op L) ((yoneda.obj W).map i.op xW) = f.app (op L) (Z.map k.op xZ)
  rw [wA.naturality_apply, hlk, ← f.naturality_apply]

private lemma compactSpace_pullback_of_surj_chart {A₁ A₂ : SchemePresheaf.{u}} {T S W : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T) (s : S ⟶ T)
    (wA : yoneda.obj W ⟶ pullback q₂ (yoneda.map s)) (wT : W ⟶ T) (wS : W ⟶ S)
    (hwA_surj : Function.Surjective (fun x : W => Points.map wA (schemePoint W x)))
    (hwT_eq : yoneda.map wT = wA ≫ pullback.fst q₂ (yoneda.map s) ≫ q₂)
    (hwA_snd : wA ≫ pullback.snd q₂ (yoneda.map s) = yoneda.map wS)
    (hwS : wS ≫ s = wT)
    [CompactSpace (Points (pullback q₁ (yoneda.map wT)))] :
    CompactSpace (Points (pullback (pullback.fst q₁ q₂ ≫ q₁) (yoneda.map s))) := by
  let q₁₂ : pullback q₁ q₂ ⟶ yoneda.obj T := pullback.fst q₁ q₂ ≫ q₁
  let A₂' : SchemePresheaf.{u} := pullback q₂ (yoneda.map s)
  let g : pullback q₁ (yoneda.map wT) ⟶ pullback q₁₂ (yoneda.map s) :=
    pullback.lift
      (pullback.lift (pullback.fst q₁ (yoneda.map wT))
        (pullback.snd q₁ (yoneda.map wT) ≫ wA ≫ pullback.fst q₂ (yoneda.map s))
        (by rw [Category.assoc, Category.assoc, ← hwT_eq, pullback.condition]))
      (pullback.snd q₁ (yoneda.map wT) ≫ yoneda.map wS)
      (by
        simp only [q₁₂, ← Category.assoc, pullback.lift_fst]
        rw [Category.assoc, ← Functor.map_comp, hwS, pullback.condition])
  have hg_surj : Function.Surjective (Points.map g) := by
    intro z
    obtain ⟨zf, rfl⟩ := Points.exists_rep z
    let toA₂' : pullback q₁₂ (yoneda.map s) ⟶ A₂' :=
      pullback.lift (pullback.fst q₁₂ (yoneda.map s) ≫ pullback.snd q₁ q₂)
        (pullback.snd q₁₂ (yoneda.map s))
        (by
          rw [Category.assoc, ← pullback.condition (f := q₁) (g := q₂), ← Category.assoc]
          exact pullback.condition (f := q₁₂) (g := yoneda.map s))
    let p₂ : Points A₂' := Points.mk ⟨zf.S, zf.isSpecOfField, toA₂'.app _ zf.x⟩
    obtain ⟨xW, hxW⟩ := hwA_surj p₂
    obtain ⟨L, hL, i, k, hlk⟩ := (points_mk_eq_iff
      (a := ⟨Spec (W.residueField xW), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        wA.app _ (W.fromSpecResidueField xW)⟩)
      (b := ⟨zf.S, zf.isSpecOfField, toA₂'.app _ zf.x⟩)).1
      (by simpa only [schemePoint_eq, Points.map_mk] using hxW)
    let lW : L ⟶ W := i ≫ W.fromSpecResidueField xW
    let a₁ : yoneda.obj L ⟶ A₁ :=
      yoneda.map k ≫ yonedaEquiv.symm zf.x ≫
        pullback.fst q₁₂ (yoneda.map s) ≫ pullback.fst q₁ q₂
    have hlW_A₂' : yoneda.map lW ≫ wA = yoneda.map k ≫ yonedaEquiv.symm zf.x ≫ toA₂' :=
      yoneda_map_eq_of_points_eq wA toA₂' (W.fromSpecResidueField xW) zf.x i k hlk
    have h_toA₂'_fst : toA₂' ≫ pullback.fst q₂ (yoneda.map s) =
        pullback.fst q₁₂ (yoneda.map s) ≫ pullback.snd q₁ q₂ := pullback.lift_fst _ _ _
    have h_toA₂'_snd : toA₂' ≫ pullback.snd q₂ (yoneda.map s) =
        pullback.snd q₁₂ (yoneda.map s) := pullback.lift_snd _ _ _
    have hcond : a₁ ≫ q₁ = yoneda.map lW ≫ yoneda.map wT := by
      rw [hwT_eq, ← Category.assoc, hlW_A₂']
      calc a₁ ≫ q₁
          = yoneda.map k ≫ yonedaEquiv.symm zf.x ≫ pullback.fst q₁₂ (yoneda.map s) ≫
              (pullback.fst q₁ q₂ ≫ q₁) := by simp only [a₁, Category.assoc]
        _ = yoneda.map k ≫ yonedaEquiv.symm zf.x ≫ pullback.fst q₁₂ (yoneda.map s) ≫
              (pullback.snd q₁ q₂ ≫ q₂) := by rw [pullback.condition (f := q₁) (g := q₂)]
        _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x ≫ toA₂') ≫
              pullback.fst q₂ (yoneda.map s) ≫ q₂ := by
            simp only [Category.assoc, ← Category.assoc toA₂', h_toA₂'_fst]
    let u : yoneda.obj L ⟶ pullback q₁ (yoneda.map wT) :=
      pullback.lift a₁ (yoneda.map lW) hcond
    refine ⟨Points.mk ⟨L, hL, yonedaEquiv u⟩, ?_⟩
    have hu_g : u ≫ g = yoneda.map k ≫ yonedaEquiv.symm zf.x := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · calc (u ≫ g) ≫ pullback.fst q₁₂ (yoneda.map s) ≫ pullback.fst q₁ q₂
              = u ≫ (g ≫ pullback.fst q₁₂ (yoneda.map s)) ≫ pullback.fst q₁ q₂ := by
                simp only [Category.assoc]
            _ = u ≫ pullback.fst q₁ (yoneda.map wT) := by
                rw [pullback.lift_fst, pullback.lift_fst]
            _ = a₁ := pullback.lift_fst _ _ _
            _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x) ≫ pullback.fst q₁₂ (yoneda.map s) ≫
                  pullback.fst q₁ q₂ := by simp only [a₁, Category.assoc]
        · calc (u ≫ g) ≫ pullback.fst q₁₂ (yoneda.map s) ≫ pullback.snd q₁ q₂
              = u ≫ (g ≫ pullback.fst q₁₂ (yoneda.map s)) ≫ pullback.snd q₁ q₂ := by
                simp only [Category.assoc]
            _ = (u ≫ pullback.snd q₁ (yoneda.map wT)) ≫ wA ≫ pullback.fst q₂ (yoneda.map s) := by
                rw [pullback.lift_fst, pullback.lift_snd]; simp only [Category.assoc]
            _ = (yoneda.map lW ≫ wA) ≫ pullback.fst q₂ (yoneda.map s) := by
                rw [pullback.lift_snd, Category.assoc]
            _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x) ≫ (toA₂' ≫ pullback.fst q₂ (yoneda.map s)) := by
                rw [hlW_A₂']; simp only [Category.assoc]
            _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x) ≫ pullback.fst q₁₂ (yoneda.map s) ≫
                  pullback.snd q₁ q₂ := by rw [h_toA₂'_fst]
      · calc (u ≫ g) ≫ pullback.snd q₁₂ (yoneda.map s)
            = u ≫ g ≫ pullback.snd q₁₂ (yoneda.map s) := Category.assoc _ _ _
          _ = (u ≫ pullback.snd q₁ (yoneda.map wT)) ≫ wA ≫ pullback.snd q₂ (yoneda.map s) := by
              rw [pullback.lift_snd, hwA_snd]; simp only [Category.assoc]
          _ = (yoneda.map lW ≫ wA) ≫ pullback.snd q₂ (yoneda.map s) := by
              rw [pullback.lift_snd, Category.assoc]
          _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x) ≫ (toA₂' ≫ pullback.snd q₂ (yoneda.map s)) := by
              rw [hlW_A₂']; simp only [Category.assoc]
          _ = (yoneda.map k ≫ yonedaEquiv.symm zf.x) ≫ pullback.snd q₁₂ (yoneda.map s) := by
              rw [h_toA₂'_snd]
    have hval : g.app (op L) (yonedaEquiv u) = (pullback q₁₂ (yoneda.map s)).map k.op zf.x := by
      have h := congrArg yonedaEquiv hu_g
      rw [yonedaEquiv_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply] at h
      exact h
    simp only [Points.map_mk]
    exact Points.sound ⟨L, hL, 𝟙 L, k, by simpa using hval⟩
  rw [← isCompact_univ_iff, ← hg_surj.range_eq, ← Set.image_univ]
  exact isCompact_univ.image (pointsMap_continuous g)

private lemma isQuasiCompactHom_pullback {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T)
    (hq₁ : IsQuasiCompactHom q₁) (hq₂ : IsQuasiCompactHom q₂)
    (hπ₂ : HoldsViaSome @LocallyOfFiniteType q₂) :
    IsQuasiCompactHom (pullback.fst q₁ q₂ ≫ q₁) := by
  let P := pullback q₁ q₂
  let q₁₂ : P ⟶ yoneda.obj T := pullback.fst q₁ q₂ ≫ q₁
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @Surjective.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Etale.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Surjective.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  intro V hV s
  obtain ⟨π₂, _⟩ := hπ₂
  let u₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ q₂)
  have hu₂ : yoneda.map u₂ = π₂.a ≫ q₂ := yoneda.map_preimage _
  let U₂' := pullback u₂ s
  let A₂' := pullback q₂ (yoneda.map s)
  let a₂' : yoneda.obj U₂' ⟶ A₂' :=
    pullback.lift (yoneda.map (pullback.fst u₂ s) ≫ π₂.a)
      (yoneda.map (pullback.snd u₂ s))
      (by rw [Category.assoc, ← hu₂, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
  have ha₂'_pb : IsPullback a₂' (yoneda.map (pullback.fst u₂ s))
      (pullback.fst q₂ (yoneda.map s)) π₂.a := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk a₂' (yoneda.map (pullback.fst u₂ s)) (by simp [a₂'])) fun c => ?_)
    have hcond : c.snd ≫ yoneda.map u₂ =
        (c.fst ≫ pullback.snd q₂ (yoneda.map s)) ≫ yoneda.map s := by
      rw [hu₂, ← Category.assoc, ← c.condition, Category.assoc, pullback.condition, Category.assoc]
    have h_iso : IsLimit (PullbackCone.mk (yoneda.map (pullback.fst u₂ s))
        (yoneda.map (pullback.snd u₂ s))
        (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])) :=
      isLimitPullbackConeMapOfIsLimit yoneda _ (pullbackIsPullback u₂ s)
    let m : c.pt ⟶ yoneda.obj U₂' :=
      PullbackCone.IsLimit.lift h_iso c.snd (c.fst ≫ pullback.snd q₂ (yoneda.map s)) hcond
    have hm1 : m ≫ yoneda.map (pullback.fst u₂ s) = c.snd :=
      PullbackCone.IsLimit.lift_fst h_iso _ _ hcond
    have hm2 : m ≫ yoneda.map (pullback.snd u₂ s) = c.fst ≫ pullback.snd q₂ (yoneda.map s) :=
      PullbackCone.IsLimit.lift_snd h_iso _ _ hcond
    refine ⟨m, ?_, hm1, ?_⟩
    · apply pullback.hom_ext
      · dsimp only [PullbackCone.mk_fst]
        calc (m ≫ a₂') ≫ pullback.fst q₂ (yoneda.map s)
            = m ≫ a₂' ≫ pullback.fst q₂ (yoneda.map s) := Category.assoc _ _ _
          _ = m ≫ yoneda.map (pullback.fst u₂ s) ≫ π₂.a := by rw [pullback.lift_fst]
          _ = (m ≫ yoneda.map (pullback.fst u₂ s)) ≫ π₂.a := (Category.assoc _ _ _).symm
          _ = c.snd ≫ π₂.a := by rw [hm1]
          _ = c.fst ≫ pullback.fst q₂ (yoneda.map s) := c.condition.symm
      · dsimp only [PullbackCone.mk_fst]
        calc (m ≫ a₂') ≫ pullback.snd q₂ (yoneda.map s)
            = m ≫ a₂' ≫ pullback.snd q₂ (yoneda.map s) := Category.assoc _ _ _
          _ = m ≫ yoneda.map (pullback.snd u₂ s) := by rw [pullback.lift_snd]
          _ = c.fst ≫ pullback.snd q₂ (yoneda.map s) := hm2
    · intro k hk₁ hk₂
      refine PullbackCone.IsLimit.hom_ext h_iso ?_ ?_
      · exact hk₂.trans hm1.symm
      · have h2 := congrArg (· ≫ pullback.snd q₂ (yoneda.map s)) hk₁
        simpa [a₂', Category.assoc] using h2.trans hm2.symm
  have ha₂'_et : MorphismProperty.presheaf @Etale a₂' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback ha₂'_pb.flip π₂.isEtaleAtlas.etale
  have ha₂'_surj : MorphismProperty.presheaf @Surjective a₂' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback ha₂'_pb.flip π₂.isEtaleAtlas.surjective
  have ha₂'_open : IsOpenMap (fun y : U₂' => Points.map a₂' (schemePoint U₂' y)) :=
    etale_points_isOpenMap a₂' ha₂'_et
  let 𝒰 := U₂'.affineCover
  let O : 𝒰.I₀ → Set (Points A₂') := fun j =>
    (fun y : U₂' => Points.map a₂' (schemePoint U₂' y)) '' Set.range (𝒰.f j)
  have hO_open : ∀ j, IsOpen (O j) := fun j =>
    ha₂'_open _ (𝒰.f j).isOpenEmbedding.isOpen_range
  have hO_cover : (Set.univ : Set (Points A₂')) ⊆ ⋃ j, O j := by
    intro p _
    obtain ⟨pf, rfl⟩ := Points.exists_rep p
    have hsurj : Surjective (ha₂'_surj.rep.snd (yonedaEquiv.symm pf.x)) :=
      ha₂'_surj.property_snd _
    obtain ⟨t⟩ := (isSpecOfField_subsingleton pf.isSpecOfField).2
    obtain ⟨z, hz⟩ := hsurj.surj t
    let y : U₂' := ha₂'_surj.rep.fst' (yonedaEquiv.symm pf.x) z
    obtain ⟨j, x, hx⟩ := 𝒰.exists_eq y
    refine Set.mem_iUnion.2 ⟨j, y, ⟨x, hx⟩, ?_⟩
    have hw : yoneda.map (ha₂'_surj.rep.fst' (yonedaEquiv.symm pf.x)) ≫ a₂' =
        yoneda.map (ha₂'_surj.rep.snd (yonedaEquiv.symm pf.x)) ≫ yonedaEquiv.symm pf.x := by
      simpa [ha₂'_surj.rep.map_fst'] using ha₂'_surj.rep.w (yonedaEquiv.symm pf.x)
    have hpt_eq : Points.map a₂' (schemePoint U₂' y) =
        Points.map (yonedaEquiv.symm pf.x)
          (schemePoint pf.S (ha₂'_surj.rep.snd (yonedaEquiv.symm pf.x) z)) := by
      rw [← schemePoint_map (ha₂'_surj.rep.fst' _), ← pointsMap_comp, hw, pointsMap_comp,
        schemePoint_map]
    dsimp only
    rw [hpt_eq, hz]
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (pf.S.residueField t), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, pf.S.fromSpecResidueField t, ?_⟩
    change A₂'.map (𝟙 _).op (A₂'.map (pf.S.fromSpecResidueField t).op pf.x) =
      A₂'.map (pf.S.fromSpecResidueField t).op pf.x
    simp
  have : CompactSpace (Points A₂') := hq₂ V hV s
  obtain ⟨S_fin, hS_cover⟩ := isCompact_univ.elim_finite_subcover O hO_open hO_cover
  let W : Scheme.{u} := ∐ fun j : S_fin => 𝒰.X j.1
  let eW : W ⟶ Spec (CommRingCat.of (∀ j : S_fin, Γ(𝒰.X j.1, ⊤))) :=
    (Limits.Sigma.mapIso fun j : S_fin => (𝒰.X j.1).isoSpec).hom ≫
      sigmaSpec fun j : S_fin => Γ(𝒰.X j.1, ⊤)
  have hW_aff : IsAffine W := IsAffine.of_isIso eW
  let wU : W ⟶ U₂' := Sigma.desc fun j : S_fin => 𝒰.f j.1
  let wA : yoneda.obj W ⟶ A₂' := yoneda.map wU ≫ a₂'
  have hwA_surj : Function.Surjective (fun x : W => Points.map wA (schemePoint W x)) := by
    intro p
    obtain ⟨j, hj, y, ⟨x, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 (hS_cover (Set.mem_univ p))
    refine ⟨Sigma.ι (fun j : S_fin => 𝒰.X j.1) ⟨j, hj⟩ x, ?_⟩
    have hι : Sigma.ι (fun j : S_fin => 𝒰.X j.1) ⟨j, hj⟩ ≫ wU = 𝒰.f j :=
      Sigma.ι_comp_desc _ _
    dsimp only
    rw [show wA = yoneda.map wU ≫ a₂' from rfl, pointsMap_comp, schemePoint_map,
      ← Scheme.Hom.comp_apply, hι]
  let wT : W ⟶ T := wU ≫ pullback.snd u₂ s ≫ s
  have hwT_eq : yoneda.map wT = wA ≫ pullback.fst q₂ (yoneda.map s) ≫ q₂ := by
    rw [Functor.map_comp, Functor.map_comp]
    have h1 : a₂' ≫ pullback.fst q₂ (yoneda.map s) ≫ q₂ =
        yoneda.map (pullback.snd u₂ s) ≫ yoneda.map s := by
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, ← hu₂, ← Functor.map_comp,
        ← Functor.map_comp, pullback.condition]
    rw [show wA = yoneda.map wU ≫ a₂' from rfl, Category.assoc, h1]
  have hwA_snd : wA ≫ pullback.snd q₂ (yoneda.map s) = yoneda.map (wU ≫ pullback.snd u₂ s) := by
    rw [Functor.map_comp, show wA = yoneda.map wU ≫ a₂' from rfl, Category.assoc,
      pullback.lift_snd]
  have hwS : (wU ≫ pullback.snd u₂ s) ≫ s = wT := by simp [wT, Category.assoc]
  have : CompactSpace (Points (pullback q₁ (yoneda.map wT))) := hq₁ W hW_aff wT
  exact compactSpace_pullback_of_surj_chart q₁ q₂ s wA wT (wU ≫ pullback.snd u₂ s)
    hwA_surj hwT_eq hwA_snd hwS

private lemma isProperHom_pullback {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q₁ : A₁ ⟶ yoneda.obj T) (q₂ : A₂ ⟶ yoneda.obj T)
    (hq₁ : IsProperHom q₁) (hq₂ : IsProperHom q₂) :
    IsProperHom (pullback.fst q₁ q₂ ≫ q₁) :=
  ⟨isSeparatedHom_pullback q₁ q₂ hq₁.1 hq₂.1,
   ⟨⟨isQuasiCompactHom_pullback q₁ q₂ hq₁.2.1.1 hq₂.2.1.1 hq₂.2.1.2,
     holdsViaSome_of_isPullback (IsPullback.of_hasPullback q₁ q₂) hq₁.2.1.2 hq₂.2.1.2⟩,
    isUniversallyClosedHom_pullback q₁ q₂ hq₁.2.2 hq₂.2.2⟩⟩


/-! ### Typed helpers for `SpaceRep.isomSpace` -/

private noncomputable def mkT {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (w : d.unop ⟶ T) :
    (schemeStack T).toSchPseudofunctor.obj ⟨d⟩ := ⟨⟨w⟩⟩

private lemma mkT_ext {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (h : w₁ = w₂) :
    mkT w₁ = mkT w₂ := congrArg mkT h

private noncomputable def castIso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)) :
    (c₁.app ⟨d⟩).toFunctor.obj (mkT w₂) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₂) := by
  subst hw; exact φ

private lemma castIso_rfl {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w : d.unop ⟶ T}
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)) :
    castIso rfl φ = φ := rfl

private lemma castIso_trans {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ w₃ : d.unop ⟶ T} (h₁ : w₁ = w₂) (h₂ : w₂ = w₃)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)) :
    castIso h₂ (castIso h₁ φ) = castIso (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

private lemma castIso_isoTrans {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ c₃ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁))
    (ψ : (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₃.app ⟨d⟩).toFunctor.obj (mkT w₁)) :
    castIso hw (φ ≪≫ ψ) = castIso hw φ ≪≫ castIso hw ψ := by
  subst hw; rfl

private lemma castIso_map {T : Scheme.{u}} {G H : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G} (h : G.StrongTrans H)
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)) :
    (h.app ⟨d⟩).toFunctor.mapIso (castIso hw φ) =
      castIso (c₁ := c₁.vcomp h) (c₂ := c₂.vcomp h) hw ((h.app ⟨d⟩).toFunctor.mapIso φ) := by
  subst hw; rfl

private lemma castIso_inj {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    {φ₁ φ₂ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)}
    (h : castIso hw φ₁ = castIso hw φ₂) : φ₁ = φ₂ := by
  subst hw; exact h

private lemma castIso_dep {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ}
    (F : ∀ w : d.unop ⟶ T, (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
    {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂) :
    castIso hw (F w₁) = F w₂ := by
  subst hw; rfl

private lemma catPullback_mk_eq_of_castIso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    {φ₁ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)}
    {φ₂ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₂) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₂)}
    (hφ : castIso hw φ₁ = φ₂) :
    (⟨mkT w₁, mkT w₁, φ₁⟩ : CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor) =
      ⟨mkT w₂, mkT w₂, φ₂⟩ := by
  subst hw
  rw [castIso_rfl] at hφ
  rw [hφ]

private noncomputable def pullIso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T}
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)) :
    (c₁.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w)) ≅
      (c₂.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w)) :=
  (Cat.Hom.toNatIso (c₁.naturality u.toLoc)).app (mkT w) ≪≫
    (G.map u.toLoc).toFunctor.mapIso φ ≪≫
    ((Cat.Hom.toNatIso (c₂.naturality u.toLoc)).app (mkT w)).symm

private lemma pullIso_castIso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)) :
    pullIso u (castIso hw φ) = castIso (congrArg (u.unop ≫ ·) hw) (pullIso u φ) := by
  subst hw; rfl

private lemma pullIso_isoTrans {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ c₃ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T}
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
    (ψ : (c₂.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₃.app ⟨d⟩).toFunctor.obj (mkT w)) :
    pullIso u (φ ≪≫ ψ) = pullIso u φ ≪≫ pullIso u ψ := by
  ext
  change (c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
      (G.map u.toLoc).toFunctor.map (φ.hom ≫ ψ.hom) ≫
      (c₃.naturality u.toLoc).inv.toNatTrans.app (mkT w) =
    ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
      (G.map u.toLoc).toFunctor.map φ.hom ≫
      (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) ≫
    ((c₂.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
      (G.map u.toLoc).toFunctor.map ψ.hom ≫
      (c₃.naturality u.toLoc).inv.toNatTrans.app (mkT w))
  rw [CategoryTheory.Functor.map_comp]
  have hc : (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w) ≫
      (c₂.naturality u.toLoc).hom.toNatTrans.app (mkT w) = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app (c₂.naturality u.toLoc) (mkT w)
  simp only [Category.assoc]
  congr 1; congr 1
  rw [← Category.assoc ((c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)), hc, Category.id_comp]

private lemma pullIso_map {T : Scheme.{u}} {G H : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G} (h : G.StrongTrans H)
    {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T}
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)) :
    (h.app ⟨d'⟩).toFunctor.mapIso (pullIso u φ) =
      pullIso (c₁ := c₁.vcomp h) (c₂ := c₂.vcomp h) u ((h.app ⟨d⟩).toFunctor.mapIso φ) := by
  ext
  have h1 : ((c₁.vcomp h).naturality u.toLoc).hom.toNatTrans.app (mkT w) =
      (h.app ⟨d'⟩).toFunctor.map ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w)) ≫
        (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app c₁ h u.toLoc (mkT w)
  have h2 : ((c₂.vcomp h).naturality u.toLoc).inv.toNatTrans.app (mkT w) =
      (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
        (h.app ⟨d'⟩).toFunctor.map ((c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) :=
    Pseudofunctor.StrongTrans.comp_naturality_inv_app c₂ h u.toLoc (mkT w)
  have hnat : (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
      (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) =
      (h.app ⟨d'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map φ.hom) ≫
        (h.naturality u.toLoc).hom.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) :=
    ((h.naturality u.toLoc).hom.toNatTrans.naturality φ.hom).symm
  have hcancel : (h.naturality u.toLoc).hom.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
      (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) = 𝟙 _ :=
    Cat.Hom.hom_inv_id_toNatTrans_app (h.naturality u.toLoc) _
  change (h.app ⟨d'⟩).toFunctor.map ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
      (G.map u.toLoc).toFunctor.map φ.hom ≫
      (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) =
    ((c₁.vcomp h).naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
      (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) ≫
      ((c₂.vcomp h).naturality u.toLoc).inv.toNatTrans.app (mkT w)
  rw [h1, h2, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hmid : (h.app ⟨d'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map φ.hom) =
      (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
        (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) ≫
        (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) := by
    rw [← Category.assoc, hnat, Category.assoc, hcancel]
    exact (Category.comp_id _).symm
  rw [hmid]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm

private noncomputable def isomOf {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂) (d : Scheme.{u}ᵒᵖ) (r : S.isomSpace.obj d) :
    (c₁.app ⟨d⟩).toFunctor.obj (mkT (S.isomToBase.app d r)) ≅
      (c₂.app ⟨d⟩).toFunctor.obj (mkT (S.isomToBase.app d r)) := by
  let x : S.space.obj d := (equalizer.ι S.toSource S.toBase).app d r
  let obj := (S.equiv d).obj ⟨⟨x⟩⟩
  have h1 : obj.fst = mkT (S.isomToBase.app d r) := by
    have hcond := congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
      (equalizer.condition S.toSource S.toBase)
    exact ULift.ext (Discrete.ext hcond)
  have h2 : obj.snd = mkT (S.isomToBase.app d r) := ULift.ext (Discrete.ext rfl)
  exact (c₁.app ⟨d⟩).toFunctor.mapIso (eqToIso h1.symm) ≪≫ obj.iso ≪≫
    (c₂.app ⟨d⟩).toFunctor.mapIso (eqToIso h2)

private lemma isomOf_eq_of_iso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} (r : S.isomSpace.obj d)
    {w : d.unop ⟶ T} (hw : S.isomToBase.app d r = w)
    (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
    (e : (S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩ ≅ ⟨mkT w, mkT w, φ⟩) :
    castIso hw (isomOf S d r) = φ := by
  subst hw
  rw [castIso_rfl]
  ext
  dsimp only [isomOf]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  have h1 : ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).fst =
      mkT (S.isomToBase.app d r) :=
    ULift.ext (Discrete.ext (congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
      (equalizer.condition S.toSource S.toBase)))
  have h2 : ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).snd =
      mkT (S.isomToBase.app d r) := ULift.ext (Discrete.ext rfl)
  have hL : eqToHom h1.symm ≫ e.hom.fst = 𝟙 _ := hom_schemeFibre_eq _ _
  have hR : e.hom.snd = eqToHom h2 := hom_schemeFibre_eq _ _
  calc (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
        ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).iso.hom ≫
        (c₂.app ⟨d⟩).toFunctor.map (eqToHom h2)
      = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
          (((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).iso.hom ≫
            (c₂.app ⟨d⟩).toFunctor.map e.hom.snd) := by rw [← hR]
    _ = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
          ((c₁.app ⟨d⟩).toFunctor.map e.hom.fst ≫ φ.hom) := by rw [← e.hom.w]
    _ = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm ≫ e.hom.fst) ≫ φ.hom := by
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    _ = φ.hom := by rw [hL, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma castIso_isomOf_eq {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} {r₁ r₂ : S.isomSpace.obj d} (hr : r₁ = r₂)
    {w : d.unop ⟶ T} (hw₁ : S.isomToBase.app d r₁ = w) (hw₂ : S.isomToBase.app d r₂ = w) :
    castIso hw₁ (isomOf S d r₁) = castIso hw₂ (isomOf S d r₂) := by
  subst hr; rfl

private lemma isomOf_nat {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂) {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (r : S.isomSpace.obj d) :
    castIso (S.isomToBase.naturality_apply u r) (isomOf S d' (S.isomSpace.map u r)) =
      pullIso u (isomOf S d r) := by
  let x := (equalizer.ι S.toSource S.toBase).app d r
  let x' := (equalizer.ι S.toSource S.toBase).app d' (S.isomSpace.map u r)
  have hx' : x' = S.space.map u x := (equalizer.ι S.toSource S.toBase).naturality_apply u r
  have h1 : ((S.equiv d).obj ⟨⟨x⟩⟩).fst = mkT (S.isomToBase.app d r) :=
    ULift.ext (Discrete.ext (congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
      (equalizer.condition S.toSource S.toBase)))
  have h2 : ((S.equiv d).obj ⟨⟨x⟩⟩).snd = mkT (S.isomToBase.app d r) := ULift.ext (Discrete.ext rfl)
  let e₀ : (S.equiv d).obj ⟨⟨x⟩⟩ ≅ ⟨mkT (S.isomToBase.app d r), mkT (S.isomToBase.app d r), isomOf S d r⟩ :=
    CategoricalPullback.mkIso (eqToIso h1) (eqToIso h2) (by
      dsimp only [isomOf]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl)
  have hobj'_eq : (S.equiv d').obj ⟨⟨x'⟩⟩ = (S.equiv d').obj ⟨⟨S.space.map u x⟩⟩ :=
    congrArg (fun t => (S.equiv d').obj ⟨⟨t⟩⟩) hx'
  let e : (S.equiv d').obj ⟨⟨x'⟩⟩ ≅
      ⟨mkT (u.unop ≫ S.isomToBase.app d r), mkT (u.unop ≫ S.isomToBase.app d r),
        pullIso u (isomOf S d r)⟩ :=
    eqToIso hobj'_eq ≪≫ (S.naturality u).app ⟨⟨x⟩⟩ ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).mapIso e₀
  exact isomOf_eq_of_iso S (S.isomSpace.map u r) (S.isomToBase.naturality_apply u r)
    (pullIso u (isomOf S d r)) e

private lemma isomSpace_ext {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} {r₁ r₂ : S.isomSpace.obj d}
    (hw : S.isomToBase.app d r₁ = S.isomToBase.app d r₂)
    (hφ : castIso hw (isomOf S d r₁) = isomOf S d r₂) : r₁ = r₂ := by
  have := S.isEquivalence
  let x₁ := (equalizer.ι S.toSource S.toBase).app d r₁
  let x₂ := (equalizer.ι S.toSource S.toBase).app d r₂
  have h1₁ : ((S.equiv d).obj ⟨⟨x₁⟩⟩).fst = mkT (S.isomToBase.app d r₁) :=
    ULift.ext (Discrete.ext (congrArg (fun t : S.isomSpace ⟶ yoneda.obj T => t.app d r₁)
      (equalizer.condition S.toSource S.toBase)))
  have h2₁ : ((S.equiv d).obj ⟨⟨x₁⟩⟩).snd = mkT (S.isomToBase.app d r₁) :=
    ULift.ext (Discrete.ext rfl)
  have h1₂ : ((S.equiv d).obj ⟨⟨x₂⟩⟩).fst = mkT (S.isomToBase.app d r₂) :=
    ULift.ext (Discrete.ext (congrArg (fun t : S.isomSpace ⟶ yoneda.obj T => t.app d r₂)
      (equalizer.condition S.toSource S.toBase)))
  have h2₂ : ((S.equiv d).obj ⟨⟨x₂⟩⟩).snd = mkT (S.isomToBase.app d r₂) :=
    ULift.ext (Discrete.ext rfl)
  let e₁ : (S.equiv d).obj ⟨⟨x₁⟩⟩ ≅ ⟨mkT (S.isomToBase.app d r₁), mkT (S.isomToBase.app d r₁), isomOf S d r₁⟩ :=
    CategoricalPullback.mkIso (eqToIso h1₁) (eqToIso h2₁) (by
      dsimp only [isomOf]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl)
  let e₂ : (S.equiv d).obj ⟨⟨x₂⟩⟩ ≅ ⟨mkT (S.isomToBase.app d r₂), mkT (S.isomToBase.app d r₂), isomOf S d r₂⟩ :=
    CategoricalPullback.mkIso (eqToIso h1₂) (eqToIso h2₂) (by
      dsimp only [isomOf]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl)
  have hobj : (⟨mkT (S.isomToBase.app d r₁), mkT (S.isomToBase.app d r₁), isomOf S d r₁⟩ :
        CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor) =
      ⟨mkT (S.isomToBase.app d r₂), mkT (S.isomToBase.app d r₂), isomOf S d r₂⟩ :=
    catPullback_mk_eq_of_castIso hw hφ
  let f_cat : (S.equiv d).obj ⟨⟨x₁⟩⟩ ⟶ (S.equiv d).obj ⟨⟨x₂⟩⟩ :=
    e₁.hom ≫ eqToHom hobj ≫ e₂.inv
  have hx : x₁ = x₂ := hom_eq S.space ((S.equiv d).preimage f_cat)
  have hmono : Mono ((equalizer.ι S.toSource S.toBase).app d) :=
    (NatTrans.mono_iff_mono_app _).1 inferInstance d
  exact (mono_iff_injective _).1 hmono hx

private noncomputable def mkToIsomSpace {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (S : SpaceRep c₁ c₂)
    {Q : SchemePresheaf.{u}} (qQ : Q ⟶ yoneda.obj T)
    (φ : ∀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d),
      (c₁.app ⟨d⟩).toFunctor.obj (mkT (qQ.app d p)) ≅
        (c₂.app ⟨d⟩).toFunctor.obj (mkT (qQ.app d p)))
    (hφ_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (p : Q.obj d),
      castIso (qQ.naturality_apply u p) (φ d' (Q.map u p)) = pullIso u (φ d p)) :
    { m : Q ⟶ S.isomSpace //
        ∃ hm_base : m ≫ S.isomToBase = qQ,
        ∀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d),
          castIso (congrArg (fun t : Q ⟶ yoneda.obj T => t.app d p) hm_base)
            (isomOf S d (m.app d p)) = φ d p } := by
  have := S.isEquivalence
  let ES (d : Scheme.{u}ᵒᵖ) := (S.equiv d).asEquivalence
  let objOf (d : Scheme.{u}ᵒᵖ) (p : Q.obj d) :
      CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor :=
    ⟨mkT (qQ.app d p), mkT (qQ.app d p), φ d p⟩
  let k₀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d) := (ES d).inverse.obj (objOf d p)
  let k : Q ⟶ S.space :=
    { app := fun d => TypeCat.ofHom fun p => pt S.space (T := d.unop) (k₀ d p)
      naturality := by
        intro d d' u
        ext p
        let i₁ := (S.naturality u).app (k₀ d p)
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).mapIso
          ((ES d).counitIso.app (objOf d p))
        have hobj_eq : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).obj (objOf d p) =
            objOf d' (Q.map u p) :=
          (catPullback_mk_eq_of_castIso (qQ.naturality_apply u p) (hφ_nat u p)).symm
        let i₃ := eqToIso hobj_eq
        let i₄ := ((ES d').counitIso.app (objOf d' (Q.map u p))).symm
        exact (hom_eq S.space ((S.equiv d').preimage (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄).hom)).symm }
  have hk_src : k ≫ S.toSource = qQ := by
    ext d p
    exact hom_eq (yoneda.obj T) ((ES d).counitIso.app (objOf d p)).hom.fst
  have hk_base : k ≫ S.toBase = qQ := by
    ext d p
    exact hom_eq (yoneda.obj T) ((ES d).counitIso.app (objOf d p)).hom.snd
  let m : Q ⟶ S.isomSpace := equalizer.lift k (hk_src.trans hk_base.symm)
  have hm_base : m ≫ S.isomToBase = qQ := by
    change equalizer.lift k _ ≫ equalizer.ι S.toSource S.toBase ≫ S.toBase = qQ
    rw [← Category.assoc, equalizer.lift_ι, hk_base]
  refine ⟨m, hm_base, fun d p => ?_⟩
  have hm_x : (equalizer.ι S.toSource S.toBase).app d (m.app d p) = k.app d p :=
    congrArg (fun t : Q ⟶ S.space => t.app d p) (equalizer.lift_ι k _)
  have hobj_eq : (S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d (m.app d p)⟩⟩ =
      (S.equiv d).obj (k₀ d p) := congrArg (fun t => (S.equiv d).obj ⟨⟨t⟩⟩) hm_x
  exact isomOf_eq_of_iso S (m.app d p)
    (congrArg (fun t : Q ⟶ yoneda.obj T => t.app d p) hm_base)
    (φ d p) (eqToIso hobj_eq ≪≫ (ES d).counitIso.app (objOf d p))

/-! ### Main theorem -/

/-- For separated stacks `X`, `Y'` over a scheme `B`, an algebraic stack `Y`
over `B` whose represented isomorphism spaces (for objects with a common
structure map to `B`) are separated, and morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y`
over `B`, the diagonal of the 2-fibre product `X ×_Y Y'` is proper: for every
scheme `T` and objects `a`, `b` of it over `T` with the same structure map to
`B`, and every representation `R` of the pair, the structure map
`Isom_T(a, b) ⟶ h_T` is proper. Only separatedness of the middle stack's
isomorphism spaces is used, for the closedness of the compatibility locus. -/
theorem product_separated_dm_stack_separated_of_isom_separated {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hXsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hYalg : IsAlgebraicStack Y.X)
    (hYdiag : ∀ (T : Scheme.{u})
      (a b : StackInGroupoids.Hom (schemeStack T) Y.X),
      Y.str ((a.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        Y.str ((b.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
      ∀ R : SpaceRep a b, IsSeparatedHom R.isomToBase)
    (hY'sep : dmFiniteTypeProperStacks.IsSeparatedStack Y') :
    ∀ (T : Scheme.{u})
      (a b : StackInGroupoids.Hom (schemeStack T)
        (StackOver.twoFibreProduct f g).X),
      (StackOver.twoFibreProduct f g).str
          ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        (StackOver.twoFibreProduct f g).str
          ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
      ∀ R : SpaceRep a b, IsProperHom R.isomToBase := by
  intro T a b hstr R
  let fstP : StackInGroupoids.Hom (StackOver.twoFibreProduct f g).X X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left
  let sndP : StackInGroupoids.Hom (StackOver.twoFibreProduct f g).X Y'.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left
  let aX : StackInGroupoids.Hom (schemeStack T) X.X := a.vcomp fstP
  let bX : StackInGroupoids.Hom (schemeStack T) X.X := b.vcomp fstP
  let aY' : StackInGroupoids.Hom (schemeStack T) Y'.X := a.vcomp sndP
  let bY' : StackInGroupoids.Hom (schemeStack T) Y'.X := b.vcomp sndP
  let aY : StackInGroupoids.Hom (schemeStack T) Y.X := aX.vcomp f.left
  let bY : StackInGroupoids.Hom (schemeStack T) Y.X := bY'.vcomp g.left
  -- Check that the structure maps to `B` agree for `(aX, bX)`, `(aY', bY')`, `(aY, bY)`.
  have hstrX : X.str ((aX.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) =
      X.str ((bX.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := hstr
  have hstr_pt : ∀ (c : StackInGroupoids.Hom (schemeStack T) (StackOver.twoFibreProduct f g).X),
      Y'.str ((sndP.app (.mk (op T))).toFunctor.obj ((c.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) =
        X.str ((fstP.app (.mk (op T))).toFunctor.obj ((c.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) := by
    intro c
    let obj := (c.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
    calc Y'.str obj.snd
        = Y.str ((g.left.app (.mk (op T))).toFunctor.obj obj.snd) := (g.str_app T obj.snd).symm
      _ = Y.str ((f.left.app (.mk (op T))).toFunctor.obj obj.fst) :=
          (hom_eq (yoneda.obj B) ((Y.toBase.app (.mk (op T))).toFunctor.map obj.iso.hom)).symm
      _ = X.str obj.fst := f.str_app T obj.fst
  have hstrY' : Y'.str ((aY'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) =
      Y'.str ((bY'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
    (hstr_pt a).trans (hstrX.trans (hstr_pt b).symm)
  have hstrY : Y.str ((aY.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) =
      Y.str ((bY.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
    calc Y.str ((f.left.app (.mk (op T))).toFunctor.obj ((aX.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩))
        = X.str ((aX.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := f.str_app T _
      _ = X.str ((bX.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := hstrX
      _ = Y'.str ((bY'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := (hstr_pt b).symm
      _ = Y.str ((g.left.app (.mk (op T))).toFunctor.obj ((bY'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
          (g.str_app T _).symm
  -- Obtain representations `RX`, `RY'`, `RY` and their properness from separatedness of `X, Y', Y`.
  obtain ⟨RX, _⟩ := (hXsep.1.diagonal T aX).2.2 T bX
  obtain ⟨RY', _⟩ := (hY'sep.1.diagonal T aY').2.2 T bY'
  obtain ⟨RY, _⟩ := (hYalg.diagonal T aY).2.2 T bY
  have hRX_prop : IsProperHom RX.isomToBase := hXsep.2 T aX bX hstrX RX
  have hRY'_prop : IsProperHom RY'.isomToBase := hY'sep.2 T aY' bY' hstrY' RY'
  have hRY_sep : IsSeparatedHom RY.isomToBase := hYdiag T aY bY hstrY RY
  -- Fiber product `P = RX.isomSpace ×_{h_T} RY'.isomSpace` over `h_T`.
  let P := pullback RX.isomToBase RY'.isomToBase
  let pToBase : P ⟶ yoneda.obj T := pullback.fst RX.isomToBase RY'.isomToBase ≫ RX.isomToBase
  have hP_prop : IsProperHom pToBase :=
    isProperHom_pullback RX.isomToBase RY'.isomToBase hRX_prop hRY'_prop
  -- Naturality of the compatibility iso `((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso`.
  have twoFibObj_iso_nat : ∀ (c : StackInGroupoids.Hom (schemeStack T) (StackOver.twoFibreProduct f g).X)
      {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (w : d.unop ⟶ T),
      ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso =
        pullIso (c₁ := (c.vcomp fstP).vcomp f.left) (c₂ := (c.vcomp sndP).vcomp g.left) u
          ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso := by
    intro c d d' u w
    ext
    let cX := c.vcomp fstP
    let cY' := c.vcomp sndP
    let cXf := cX.vcomp f.left
    let cY'g := cY'.vcomp g.left
    let natC := (c.naturality u.toLoc).hom.toNatTrans.app (mkT w)
    let natC_inv := (c.naturality u.toLoc).inv.toNatTrans.app (mkT w)
    have hnatC_w : (f.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f.left g.left u).obj
          ((c.app ⟨d⟩).toFunctor.obj (mkT w))).iso.hom =
        ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom ≫
          (g.left.app ⟨d'⟩).toFunctor.map natC.snd := natC.w
    have hnatC_fst : natC.fst = (cX.naturality u.toLoc).hom.toNatTrans.app (mkT w) := by
      have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app c fstP u.toLoc (mkT w)
      change (cX.naturality u.toLoc).hom.toNatTrans.app (mkT w) = natC.fst ≫ 𝟙 _ at h
      rw [Category.comp_id] at h
      exact h.symm
    have hnatC_snd_inv : natC_inv.snd = (cY'.naturality u.toLoc).inv.toNatTrans.app (mkT w) := by
      have h := Pseudofunctor.StrongTrans.comp_naturality_inv_app c sndP u.toLoc (mkT w)
      change (cY'.naturality u.toLoc).inv.toNatTrans.app (mkT w) = 𝟙 _ ≫ natC_inv.snd at h
      rw [Category.id_comp] at h
      exact h.symm
    have hcomp_f : (cXf.naturality u.toLoc).hom.toNatTrans.app (mkT w) =
        (f.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
          (f.left.naturality u.toLoc).hom.toNatTrans.app ((cX.app ⟨d⟩).toFunctor.obj (mkT w)) := by
      rw [hnatC_fst]
      exact Pseudofunctor.StrongTrans.comp_naturality_hom_app cX f.left u.toLoc (mkT w)
    have hcomp_g : (cY'g.naturality u.toLoc).inv.toNatTrans.app (mkT w) =
        (g.left.naturality u.toLoc).inv.toNatTrans.app ((cY'.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
          (g.left.app ⟨d'⟩).toFunctor.map natC_inv.snd := by
      rw [hnatC_snd_inv]
      exact Pseudofunctor.StrongTrans.comp_naturality_inv_app cY' g.left u.toLoc (mkT w)
    have hnatC_snd_cancel : natC.snd ≫ natC_inv.snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd
        (Cat.Hom.hom_inv_id_toNatTrans_app (c.naturality u.toLoc) (mkT w))
    have hstep1 : ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom =
        (((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom ≫
          (g.left.app ⟨d'⟩).toFunctor.map natC.snd) ≫
          (g.left.app ⟨d'⟩).toFunctor.map natC_inv.snd := by
      rw [Category.assoc]
      erw [← CategoryTheory.Functor.map_comp, hnatC_snd_cancel, CategoryTheory.Functor.map_id,
        Category.comp_id]
    have hstep2 : ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom =
        ((f.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f.left g.left u).obj
            ((c.app ⟨d⟩).toFunctor.obj (mkT w))).iso.hom) ≫
          (g.left.app ⟨d'⟩).toFunctor.map natC_inv.snd :=
      hstep1.trans (congrArg (· ≫ (g.left.app ⟨d'⟩).toFunctor.map natC_inv.snd) hnatC_w.symm)
    refine hstep2.trans ?_
    change ((f.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
        (f.left.naturality u.toLoc).hom.toNatTrans.app ((cX.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
        (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso.hom ≫
        (g.left.naturality u.toLoc).inv.toNatTrans.app ((cY'.app ⟨d⟩).toFunctor.obj (mkT w))) ≫
      (g.left.app ⟨d'⟩).toFunctor.map natC_inv.snd =
      (cXf.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
        (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso.hom ≫
        (cY'g.naturality u.toLoc).inv.toNatTrans.app (mkT w)
    rw [hcomp_f, hcomp_g]
    exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (Category.assoc _ _ _)))) |>.trans (Category.assoc _ _ _).symm
  -- Build `u₁, u₂ : P ⟶ RY.isomSpace` over `yoneda.obj T`.
  let φ₁ : ∀ (d : Scheme.{u}ᵒᵖ) (p : P.obj d),
      (aY.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p)) ≅
        (bY.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p)) := fun d p =>
    (f.left.app ⟨d⟩).toFunctor.mapIso (isomOf RX d ((pullback.fst RX.isomToBase RY'.isomToBase).app d p)) ≪≫
      ((b.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso
  have hφ₁_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (p : P.obj d),
      castIso (pToBase.naturality_apply u p) (φ₁ d' (P.map u p)) = pullIso u (φ₁ d p) := by
    intro d d' u p
    let rX := (pullback.fst RX.isomToBase RY'.isomToBase).app d p
    have hrX' : (pullback.fst RX.isomToBase RY'.isomToBase).app d' (P.map u p) = RX.isomSpace.map u rX :=
      (pullback.fst RX.isomToBase RY'.isomToBase).naturality_apply u p
    have h1 : castIso (pToBase.naturality_apply u p)
          (isomOf RX d' ((pullback.fst RX.isomToBase RY'.isomToBase).app d' (P.map u p))) =
        pullIso u (isomOf RX d rX) :=
      (castIso_isomOf_eq RX hrX' _ _).trans (isomOf_nat RX u rX)
    have h2 : castIso (c₁ := bX.vcomp f.left) (c₂ := bY) (pToBase.naturality_apply u p)
          ((b.app ⟨d'⟩).toFunctor.obj (mkT (pToBase.app d' (P.map u p)))).iso =
        pullIso u ((b.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso :=
      (castIso_dep (c₁ := bX.vcomp f.left) (c₂ := bY)
        (fun w => ((b.app ⟨d'⟩).toFunctor.obj (mkT w)).iso) (pToBase.naturality_apply u p)).trans
        (twoFibObj_iso_nat b u (pToBase.app d p))
    dsimp only [φ₁]
    erw [castIso_isoTrans (c₁ := aY) (c₂ := bX.vcomp f.left) (c₃ := bY),
      ← castIso_map f.left, h1, pullIso_map, h2, ← pullIso_isoTrans]
    rfl
  let u₁_data := mkToIsomSpace RY pToBase φ₁ hφ₁_nat
  let u₁ : P ⟶ RY.isomSpace := u₁_data.1
  have hu₁_base : u₁ ≫ RY.isomToBase = pToBase := u₁_data.2.1
  have hRY'_base_eq : ∀ (d : Scheme.{u}ᵒᵖ) (p : P.obj d),
      RY'.isomToBase.app d ((pullback.snd RX.isomToBase RY'.isomToBase).app d p) = pToBase.app d p :=
    fun d p => (congrArg (fun t : P ⟶ yoneda.obj T => t.app d p)
      (pullback.condition (f := RX.isomToBase) (g := RY'.isomToBase))).symm
  let φ₂ : ∀ (d : Scheme.{u}ᵒᵖ) (p : P.obj d),
      (aY.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p)) ≅
        (bY.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p)) := fun d p =>
    ((a.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso ≪≫
      (g.left.app ⟨d⟩).toFunctor.mapIso
        (castIso (hRY'_base_eq d p)
          (isomOf RY' d ((pullback.snd RX.isomToBase RY'.isomToBase).app d p)))
  have hφ₂_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (p : P.obj d),
      castIso (pToBase.naturality_apply u p) (φ₂ d' (P.map u p)) = pullIso u (φ₂ d p) := by
    intro d d' u p
    let rY' := (pullback.snd RX.isomToBase RY'.isomToBase).app d p
    have hrY'' : (pullback.snd RX.isomToBase RY'.isomToBase).app d' (P.map u p) = RY'.isomSpace.map u rY' :=
      (pullback.snd RX.isomToBase RY'.isomToBase).naturality_apply u p
    have h1 : castIso (c₁ := aY) (c₂ := aY'.vcomp g.left) (pToBase.naturality_apply u p)
          ((a.app ⟨d'⟩).toFunctor.obj (mkT (pToBase.app d' (P.map u p)))).iso =
        pullIso u ((a.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso :=
      (castIso_dep (c₁ := aY) (c₂ := aY'.vcomp g.left)
        (fun w => ((a.app ⟨d'⟩).toFunctor.obj (mkT w)).iso) (pToBase.naturality_apply u p)).trans
        (twoFibObj_iso_nat a u (pToBase.app d p))
    have h2 : castIso (pToBase.naturality_apply u p)
          (castIso (hRY'_base_eq d' (P.map u p))
            (isomOf RY' d' ((pullback.snd RX.isomToBase RY'.isomToBase).app d' (P.map u p)))) =
        pullIso u (castIso (hRY'_base_eq d p) (isomOf RY' d rY')) := by
      rw [castIso_trans, pullIso_castIso, ← isomOf_nat RY' u rY', castIso_trans]
      exact castIso_isomOf_eq RY' hrY'' _ _
    dsimp only [φ₂]
    erw [castIso_isoTrans (c₁ := aY) (c₂ := aY'.vcomp g.left) (c₃ := bY),
      h1, ← castIso_map g.left, h2, pullIso_map, ← pullIso_isoTrans]
    rfl
  let u₂_data := mkToIsomSpace RY pToBase φ₂ hφ₂_nat
  let u₂ : P ⟶ RY.isomSpace := u₂_data.1
  have hu₂_base : u₂ ≫ RY.isomToBase = pToBase := u₂_data.2.1
  -- Build `toX : R.isomSpace ⟶ RX.isomSpace` and `toY' : R.isomSpace ⟶ RY'.isomSpace`.
  let toX_data := mkToIsomSpace RX R.isomToBase
    (fun d r => (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r))
    (fun {d d'} u r => by rw [← castIso_map fstP, isomOf_nat, pullIso_map])
  let toX : R.isomSpace ⟶ RX.isomSpace := toX_data.1
  have htoX_base : toX ≫ RX.isomToBase = R.isomToBase := toX_data.2.1
  let toY'_data := mkToIsomSpace RY' R.isomToBase
    (fun d r => (sndP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r))
    (fun {d d'} u r => by rw [← castIso_map sndP, isomOf_nat, pullIso_map])
  let toY' : R.isomSpace ⟶ RY'.isomSpace := toY'_data.1
  have htoY'_base : toY' ≫ RY'.isomToBase = R.isomToBase := toY'_data.2.1
  -- Lift `(toX, toY')` to `toP : R.isomSpace ⟶ P`, and show `toP ≫ u₁ = toP ≫ u₂`.
  let toP : R.isomSpace ⟶ P := pullback.lift toX toY' (htoX_base.trans htoY'_base.symm)
  have htoP_base : toP ≫ pToBase = R.isomToBase := by
    simp only [toP, pToBase, ← Category.assoc, pullback.lift_fst, htoX_base]
  have htoP_u : toP ≫ u₁ = toP ≫ u₂ := by
    ext d r
    let p := toP.app d r
    have hw1 : RY.isomToBase.app d (u₁.app d p) = pToBase.app d p :=
      congrArg (fun t : P ⟶ yoneda.obj T => t.app d p) hu₁_base
    have hw2 : RY.isomToBase.app d (u₂.app d p) = pToBase.app d p :=
      congrArg (fun t : P ⟶ yoneda.obj T => t.app d p) hu₂_base
    have hwp : pToBase.app d p = R.isomToBase.app d r :=
      congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoP_base
    have hrX : (pullback.fst RX.isomToBase RY'.isomToBase).app d p = toX.app d r :=
      congrArg (fun t : R.isomSpace ⟶ RX.isomSpace => t.app d r) (pullback.lift_fst toX toY' _)
    have hrY' : (pullback.snd RX.isomToBase RY'.isomToBase).app d p = toY'.app d r :=
      congrArg (fun t : R.isomSpace ⟶ RY'.isomSpace => t.app d r) (pullback.lift_snd toX toY' _)
    have hφ_eq : φ₁ d p = φ₂ d p := by
      apply castIso_inj hwp
      have hX_eq : castIso hwp (isomOf RX d ((pullback.fst RX.isomToBase RY'.isomToBase).app d p)) =
          (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r) :=
        (castIso_isomOf_eq RX hrX _ _).trans (toX_data.2.2 d r)
      have hY'_eq : castIso hwp (castIso (hRY'_base_eq d p)
            (isomOf RY' d ((pullback.snd RX.isomToBase RY'.isomToBase).app d p))) =
          (sndP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r) := by
        rw [castIso_trans]
        exact (castIso_isomOf_eq RY' hrY' _ _).trans (toY'_data.2.2 d r)
      have hb_eq : castIso (c₁ := bX.vcomp f.left) (c₂ := bY) hwp
            ((b.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso =
          ((b.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).iso :=
        castIso_dep (c₁ := bX.vcomp f.left) (c₂ := bY)
          (fun w => ((b.app ⟨d⟩).toFunctor.obj (mkT w)).iso) hwp
      have ha_eq : castIso (c₁ := aY) (c₂ := aY'.vcomp g.left) hwp
            ((a.app ⟨d⟩).toFunctor.obj (mkT (pToBase.app d p))).iso =
          ((a.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).iso :=
        castIso_dep (c₁ := aY) (c₂ := aY'.vcomp g.left)
          (fun w => ((a.app ⟨d⟩).toFunctor.obj (mkT w)).iso) hwp
      dsimp only [φ₁, φ₂]
      erw [castIso_isoTrans (c₁ := aY) (c₂ := bX.vcomp f.left) (c₃ := bY),
        castIso_isoTrans (c₁ := aY) (c₂ := aY'.vcomp g.left) (c₃ := bY),
        ← castIso_map f.left, ← castIso_map g.left, hX_eq, hY'_eq, hb_eq, ha_eq]
      ext
      exact (isomOf R d r).hom.w
    refine isomSpace_ext RY (hw1.trans hw2.symm) ?_
    apply castIso_inj hw2
    erw [castIso_trans, u₁_data.2.2 d p, u₂_data.2.2 d p, hφ_eq]
  -- Define the closed subfunctor `E = pullback (pullback.diagonal RY.isomToBase) ⟨u₁, u₂⟩` of `P`.
  let uPair : P ⟶ pullback RY.isomToBase RY.isomToBase :=
    pullback.lift u₁ u₂ (hu₁_base.trans hu₂_base.symm)
  let E := pullback (pullback.diagonal RY.isomToBase) uPair
  let j : E ⟶ P := pullback.snd (pullback.diagonal RY.isomToBase) uPair
  have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hj_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (pullback.diagonal RY.isomToBase) uPair) hRY_sep
  have hE_prop : IsProperHom (j ≫ pToBase) :=
    isProperHom_of_closedImmersion_comp j pToBase hj_cl hP_prop
  -- Build `toE : R.isomSpace ⟶ E` over `yoneda.obj T` and prove it is an isomorphism.
  let toE : R.isomSpace ⟶ E :=
    pullback.lift (toP ≫ u₁) toP (by
      apply pullback.hom_ext
      · simp [uPair]
      · simp [uPair, htoP_u])
  have htoE_base : toE ≫ j ≫ pToBase = R.isomToBase := by
    rw [← Category.assoc, pullback.lift_snd, htoP_base]
  have htoE_iso : IsIso toE := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    constructor
    · -- Injectivity of `toE.app d`.
      intro r₁ r₂ hEq
      have hp : toP.app d r₁ = toP.app d r₂ := by
        have := congrArg (j.app d) hEq
        simpa [toE, j, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app] using this
      have hx : toX.app d r₁ = toX.app d r₂ := by
        have := congrArg ((pullback.fst RX.isomToBase RY'.isomToBase).app d) hp
        simpa [toP, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app] using this
      have hy : toY'.app d r₁ = toY'.app d r₂ := by
        have := congrArg ((pullback.snd RX.isomToBase RY'.isomToBase).app d) hp
        simpa [toP, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app] using this
      have hw : R.isomToBase.app d r₁ = R.isomToBase.app d r₂ := by
        have := congrArg (pToBase.app d) hp
        simpa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, htoP_base] using this
      refine isomSpace_ext R hw ?_
      have hfst : (fstP.app ⟨d⟩).toFunctor.mapIso (castIso hw (isomOf R d r₁)) =
          (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r₂) := by
        erw [castIso_map fstP, ← toX_data.2.2 d r₁, ← toX_data.2.2 d r₂, castIso_trans]
        exact castIso_isomOf_eq RX hx _ _
      have hsnd : (sndP.app ⟨d⟩).toFunctor.mapIso (castIso hw (isomOf R d r₁)) =
          (sndP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r₂) := by
        erw [castIso_map sndP, ← toY'_data.2.2 d r₁, ← toY'_data.2.2 d r₂, castIso_trans]
        exact castIso_isomOf_eq RY' hy _ _
      ext
      apply CategoricalPullback.hom_ext
      · exact congrArg Iso.hom hfst
      · exact congrArg Iso.hom hsnd
    · -- Surjectivity of `toE.app d`.
      intro e
      let p : P.obj d := j.app d e
      let w : d.unop ⟶ T := pToBase.app d p
      let rX : RX.isomSpace.obj d := (pullback.fst RX.isomToBase RY'.isomToBase).app d p
      let rY' : RY'.isomSpace.obj d := (pullback.snd RX.isomToBase RY'.isomToBase).app d p
      have hwY' : RY'.isomToBase.app d rY' = w := hRY'_base_eq d p
      have hu12 : u₁.app d p = u₂.app d p := by
        have hc1 := congrArg (fun t : E ⟶ RY.isomSpace => t.app d e)
          (congrArg (· ≫ pullback.fst RY.isomToBase RY.isomToBase)
            (pullback.condition (f := pullback.diagonal RY.isomToBase) (g := uPair)))
        have hc2 := congrArg (fun t : E ⟶ RY.isomSpace => t.app d e)
          (congrArg (· ≫ pullback.snd RY.isomToBase RY.isomToBase)
            (pullback.condition (f := pullback.diagonal RY.isomToBase) (g := uPair)))
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
          uPair, pullback.lift_fst, pullback.lift_snd] at hc1 hc2
        exact hc1.symm.trans hc2
      have hφ_eq : φ₁ d p = φ₂ d p := by
        rw [← u₁_data.2.2 d p, ← u₂_data.2.2 d p]
        exact castIso_isomOf_eq RY hu12 _ _
      let isoR : (a.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (b.app ⟨d⟩).toFunctor.obj (mkT w) :=
        CategoricalPullback.mkIso (isomOf RX d rX) (castIso hwY' (isomOf RY' d rY'))
          (congrArg Iso.hom hφ_eq)
      let objR : CategoricalPullback (a.app ⟨d⟩).toFunctor (b.app ⟨d⟩).toFunctor :=
        ⟨mkT w, mkT w, isoR⟩
      have := R.isEquivalence
      let ER := (R.equiv d).asEquivalence
      let xR : R.space.obj d := pt R.space (T := d.unop) (ER.inverse.obj objR)
      have hxR_src : R.toSource.app d xR = w := hom_eq (yoneda.obj T) (ER.counitIso.app objR).hom.fst
      have hxR_base : R.toBase.app d xR = w := hom_eq (yoneda.obj T) (ER.counitIso.app objR).hom.snd
      have hxR_cond : (yonedaEquiv.symm xR : yoneda.obj d.unop ⟶ R.space) ≫ R.toSource =
          yonedaEquiv.symm xR ≫ R.toBase := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp]
        simpa only [Equiv.apply_symm_apply] using hxR_src.trans hxR_base.symm
      let r : R.isomSpace.obj d := yonedaEquiv (equalizer.lift (yonedaEquiv.symm xR) hxR_cond)
      have hr_x : (equalizer.ι R.toSource R.toBase).app d r = xR := by
        have h := congrArg yonedaEquiv (equalizer.lift_ι (yonedaEquiv.symm xR) hxR_cond)
        rw [yonedaEquiv_comp] at h
        exact h.trans (Equiv.apply_symm_apply _ xR)
      have hr_w : R.isomToBase.app d r = w := by
        change R.toBase.app d ((equalizer.ι R.toSource R.toBase).app d r) = w
        rw [hr_x]; exact hxR_base
      have hr_iso : castIso hr_w (isomOf R d r) = isoR :=
        isomOf_eq_of_iso R r hr_w isoR
          (eqToIso (congrArg (fun t => (R.equiv d).obj ⟨⟨t⟩⟩) hr_x) ≪≫ ER.counitIso.app objR)
      refine ⟨r, ?_⟩
      have htoX_r : toX.app d r = rX := by
        have hb : RX.isomToBase.app d (toX.app d r) = w :=
          (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoX_base).trans hr_w
        refine isomSpace_ext RX hb ?_
        have h1 : castIso hb (isomOf RX d (toX.app d r)) =
            castIso hr_w (castIso (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoX_base)
              (isomOf RX d (toX.app d r))) := (castIso_trans _ _ _).symm
        rw [h1, toX_data.2.2 d r, ← castIso_map fstP, hr_iso]
        rfl
      have htoY'_r : toY'.app d r = rY' := by
        have hb : RY'.isomToBase.app d (toY'.app d r) = RY'.isomToBase.app d rY' :=
          (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoY'_base).trans
            (hr_w.trans hwY'.symm)
        refine isomSpace_ext RY' hb ?_
        apply castIso_inj hwY'
        have h1 : castIso hwY' (castIso hb (isomOf RY' d (toY'.app d r))) =
            castIso hr_w (castIso (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoY'_base)
              (isomOf RY' d (toY'.app d r))) := by
          rw [castIso_trans, castIso_trans]
        rw [h1, toY'_data.2.2 d r, ← castIso_map sndP, hr_iso]
        rfl
      have htoP_r : toP.app d r = p := by
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have : (pullback.fst RX.isomToBase RY'.isomToBase).app d (toP.app d r) = toX.app d r :=
            congrArg (fun t : R.isomSpace ⟶ RX.isomSpace => t.app d r) (pullback.lift_fst toX toY' _)
          exact this.trans htoX_r
        · apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have : (pullback.snd RX.isomToBase RY'.isomToBase).app d (toP.app d r) = toY'.app d r :=
            congrArg (fun t : R.isomSpace ⟶ RY'.isomSpace => t.app d r) (pullback.lift_snd toX toY' _)
          exact this.trans htoY'_r
      have hj_mono : Mono j := mono_of_closedImmersion j hj_cl
      have hj_app_inj : Function.Injective (j.app d) :=
        (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hj_mono d)
      apply hj_app_inj
      have : j.app d (toE.app d r) = toP.app d r :=
        congrArg (fun t : R.isomSpace ⟶ P => t.app d r) (pullback.lift_snd (toP ≫ u₁) toP _)
      exact this.trans htoP_r
  exact (isProperHom_iff_of_iso (asIso toE) htoE_base).2 hE_prop

/-- For separated stacks `X`, `Y`, `Y'` over a scheme `B` and morphisms
`f : X ⟶ Y`, `g : Y' ⟶ Y` over `B`, the diagonal of the 2-fibre product
`X ×_Y Y'` is proper: for every scheme `T` and objects `a`, `b` of it over `T`
with the same structure map to `B`, and every representation `R` of the pair,
the structure map `Isom_T(a, b) ⟶ h_T` is proper. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated"]
theorem product_separated_dm_stack_separated {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hXsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hY'sep : dmFiniteTypeProperStacks.IsSeparatedStack Y') :
    ∀ (T : Scheme.{u})
      (a b : StackInGroupoids.Hom (schemeStack T)
        (StackOver.twoFibreProduct f g).X),
      (StackOver.twoFibreProduct f g).str
          ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        (StackOver.twoFibreProduct f g).str
          ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
      ∀ R : SpaceRep a b, IsProperHom R.isomToBase :=
  product_separated_dm_stack_separated_of_isom_separated f g hXsep hYsep.1
    (fun T a b h R => (hYsep.2 T a b h R).1) hY'sep

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

/-- Levelwise base change is representably flat between the total small étale sites. -/
@[blueprint "simplicial_space_etale_pullback_flat"]
theorem pullbackFunctor_representablyFlat {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) :
    RepresentablyFlat (pullbackFunctor a) := by
  -- Helper 1: identity on an algebraic space is étale.
  have isEtale_id : ∀ (B : AlgSpace.{u}), IsEtaleSpaceHom (𝟙 B) := by
    intro B
    refine isEtaleSpaceHom_of_isPullback (𝟙 B) fun T t => ?_
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t, 𝟙 (yoneda.obj T),
      IsPullback.of_vert_isIso ⟨by simp⟩,
      ⟨⟨T, 𝟙 (yoneda.obj T), .of_isIso _⟩, ?_⟩⟩
    simpa using (inferInstance : Etale (𝟙 T))
  -- Helper 2: the diagonal of an étale morphism of algebraic spaces is étale.
  have isEtale_diag : ∀ {W B : AlgSpace.{u}} (p : W ⟶ B), IsEtaleSpaceHom p →
      IsEtaleSpaceHom (ObjectProperty.homMk
        (pullback.lift (𝟙 W.obj) (𝟙 W.obj) rfl) :
          W ⟶ (⟨pullback p.hom p.hom,
            isAlgebraicSpace_pullback p.hom p.hom W.property W.property B.property⟩ : AlgSpace.{u})) := by
    intro W B p hp
    let W₂ : AlgSpace.{u} := ⟨pullback p.hom p.hom,
      isAlgebraicSpace_pullback p.hom p.hom W.property W.property B.property⟩
    let Δ : W ⟶ W₂ := ObjectProperty.homMk (pullback.lift (𝟙 W.obj) (𝟙 W.obj) rfl)
    refine isEtaleSpaceHom_of_isPullback Δ fun T t => ?_
    let P : SchemePresheaf.{u} := pullback Δ.hom t
    have hP : IsAlgebraicSpace P :=
      isAlgebraicSpace_pullback Δ.hom t W.property (IsAlgebraicSpace.yoneda_obj T) W₂.property
    let p₁ : P ⟶ W.obj := pullback.fst Δ.hom t
    let p₂ : P ⟶ yoneda.obj T := pullback.snd Δ.hom t
    refine ⟨P, hP, p₁, p₂, IsPullback.of_hasPullback Δ.hom t, ?_⟩
    -- Project `t : T ⟶ W ×_B W` to two maps `t₁, t₂ : T ⟶ W` over `B`.
    let t₁ : yoneda.obj T ⟶ W.obj := t ≫ pullback.fst p.hom p.hom
    let t₂ : yoneda.obj T ⟶ W.obj := t ≫ pullback.snd p.hom p.hom
    have ht₁₂ : t₁ ≫ p.hom = t₂ ≫ p.hom := by
      dsimp only [t₁, t₂]
      rw [Category.assoc, Category.assoc, pullback.condition]
    -- Base change `p : W ⟶ B` along `b = t₁ ≫ p : T ⟶ B`; by `hp`, it has an étale presentation `aQ : Q ⟶ R`.
    obtain ⟨b, hb⟩ : ∃ b : yoneda.obj T ⟶ B.obj, t₁ ≫ p.hom = b := ⟨t₁ ≫ p.hom, rfl⟩
    obtain ⟨R, ⟨⟨Q, aQ, haQ⟩, hQaEtale⟩⟩ := ((isEtaleSpaceHom_iff _).1 hp).2.2 T
      (HodgeAtoms.Stack.ofPresheafHom b)
    obtain ⟨rW, hrPB⟩ := R.exists_isPullback
    change IsPullback rW R.toBase p.hom b at hrPB
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    let fQ : Q ⟶ T := yoneda.preimage (aQ ≫ R.toBase)
    have hfQ_et : Etale fQ := hQaEtale
    have hfQ_eq : yoneda.map fQ = aQ ≫ R.toBase := Functor.map_preimage yoneda (aQ ≫ R.toBase)
    -- Lift `t₁` and `t₂` to sections `s₁, s₂ : T ⟶ R.space` of `R.toBase`.
    let s₁ : yoneda.obj T ⟶ R.space := hrPB.lift t₁ (𝟙 (yoneda.obj T)) (by simpa using hb)
    let s₂ : yoneda.obj T ⟶ R.space := hrPB.lift t₂ (𝟙 (yoneda.obj T)) (by simpa using ht₁₂.symm.trans hb)
    have hs₁_rW : s₁ ≫ rW = t₁ := hrPB.lift_fst _ _ _
    have hs₁_q : s₁ ≫ R.toBase = 𝟙 (yoneda.obj T) := hrPB.lift_snd _ _ _
    have hs₂_rW : s₂ ≫ rW = t₂ := hrPB.lift_fst _ _ _
    have hs₂_q : s₂ ≫ R.toBase = 𝟙 (yoneda.obj T) := hrPB.lift_snd _ _ _
    -- Pull back the étale atlas `aQ : Q ⟶ R.space` along `s₁` and `s₂`.
    have hr := haQ.relativelyRepresentable
    let T₁ : Scheme.{u} := hr.pullback s₁
    let π₁ : T₁ ⟶ T := hr.snd s₁
    let v₁ : T₁ ⟶ Q := yoneda.preimage (hr.fst s₁)
    have hπ₁_et : Etale π₁ := haQ.etale_snd s₁
    have hπ₁_surj : Surjective π₁ := haQ.surjective_snd s₁
    have hv₁_eq : yoneda.map v₁ ≫ aQ = yoneda.map π₁ ≫ s₁ := by
      rw [Functor.map_preimage]
      exact hr.w s₁
    have hv₁_fQ : v₁ ≫ fQ = π₁ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hfQ_eq, ← Category.assoc, hv₁_eq, Category.assoc, hs₁_q, Category.comp_id]
    let T₂ : Scheme.{u} := hr.pullback s₂
    let π₂ : T₂ ⟶ T := hr.snd s₂
    let v₂ : T₂ ⟶ Q := yoneda.preimage (hr.fst s₂)
    have hπ₂_et : Etale π₂ := haQ.etale_snd s₂
    have hπ₂_surj : Surjective π₂ := haQ.surjective_snd s₂
    have hv₂_eq : yoneda.map v₂ ≫ aQ = yoneda.map π₂ ≫ s₂ := by
      rw [Functor.map_preimage]
      exact hr.w s₂
    have hv₂_fQ : v₂ ≫ fQ = π₂ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hfQ_eq, ← Category.assoc, hv₂_eq, Category.assoc, hs₂_q, Category.comp_id]
    -- Common étale surjective cover `T' = T₁ ×_T T₂ ⟶ T` over which both sections lift to `Q`.
    let T' : Scheme.{u} := pullback π₁ π₂
    let πT : T' ⟶ T := pullback.fst π₁ π₂ ≫ π₁
    have hfst_et : Etale (pullback.fst π₁ π₂) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback π₁ π₂).flip hπ₂_et
    have hfst_surj : Surjective (pullback.fst π₁ π₂) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback π₁ π₂).flip hπ₂_surj
    have hπT_et : Etale πT := MorphismProperty.comp_mem _ _ _ hfst_et hπ₁_et
    have hπT_surj : Surjective πT := MorphismProperty.comp_mem _ _ _ hfst_surj hπ₁_surj
    let u₁ : T' ⟶ Q := pullback.fst π₁ π₂ ≫ v₁
    let u₂ : T' ⟶ Q := pullback.snd π₁ π₂ ≫ v₂
    have hu₁_fQ : u₁ ≫ fQ = πT := by
      dsimp only [u₁, πT]
      rw [Category.assoc, hv₁_fQ]
    have hu₂_fQ : u₂ ≫ fQ = πT := by
      dsimp only [u₂, πT]
      rw [Category.assoc, hv₂_fQ, ← pullback.condition]
    have hu₁_aQ : yoneda.map u₁ ≫ aQ = yoneda.map πT ≫ s₁ := by
      dsimp only [u₁, πT]
      rw [Functor.map_comp, Category.assoc, hv₁_eq, Functor.map_comp, Category.assoc]
    have hu₂_aQ : yoneda.map u₂ ≫ aQ = yoneda.map πT ≫ s₂ := by
      dsimp only [u₂, πT]
      rw [Functor.map_comp, Category.assoc, hv₂_eq, ← Category.assoc, ← Functor.map_comp,
        ← pullback.condition, Functor.map_comp, Category.assoc]
    -- The equivalence relation scheme `RQ = Q ×_{R.space} Q` maps étalely to `Q ×_T Q`.
    let RQ : Scheme.{u} := hr.pullback aQ
    let r₁ : RQ ⟶ Q := yoneda.preimage (hr.fst aQ)
    let r₂ : RQ ⟶ Q := hr.snd aQ
    have hr₂_et : Etale r₂ := haQ.etale_snd aQ
    have hrQ_pb : IsPullback (yoneda.map r₁) (yoneda.map r₂) aQ aQ := by
      rw [Functor.map_preimage]
      exact hr.isPullback aQ
    have hr₁₂_fQ : r₁ ≫ fQ = r₂ ≫ fQ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, hfQ_eq, ← Category.assoc, ← Category.assoc, hrQ_pb.w]
    let QQ : Scheme.{u} := pullback fQ fQ
    let r : RQ ⟶ QQ := pullback.lift r₁ r₂ hr₁₂_fQ
    have hr_snd : r ≫ pullback.snd fQ fQ = r₂ := pullback.lift_snd _ _ _
    have hQQ_snd_et : Etale (pullback.snd fQ fQ) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback fQ fQ) hfQ_et
    have hr_et : Etale r := by
      have : Etale (pullback.snd fQ fQ) := hQQ_snd_et
      have : Etale (r ≫ pullback.snd fQ fQ) := hr_snd.symm ▸ hr₂_et
      exact Etale.of_comp r (pullback.snd fQ fQ)
    -- Pull back `r : RQ ⟶ Q ×_T Q` along `(u₁, u₂) : T' ⟶ Q ×_T Q` to obtain the étale presentation `P'`.
    let h : T' ⟶ QQ := pullback.lift u₁ u₂ (hu₁_fQ.trans hu₂_fQ.symm)
    let P' : Scheme.{u} := pullback h r
    let πP' : P' ⟶ T' := pullback.fst h r
    have hπP'_et : Etale πP' :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback h r).flip hr_et
    have hπP'T_et : Etale (πP' ≫ πT) := MorphismProperty.comp_mem _ _ _ hπP'_et hπT_et
    have hP'_s_eq : yoneda.map (πP' ≫ πT) ≫ s₁ = yoneda.map (πP' ≫ πT) ≫ s₂ := by
      rw [Functor.map_comp, Category.assoc, ← hu₁_aQ, Category.assoc, ← hu₂_aQ,
        ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      have h1 : πP' ≫ u₁ = pullback.snd h r ≫ r₁ := by
        calc πP' ≫ u₁ = πP' ≫ h ≫ pullback.fst fQ fQ := by rw [pullback.lift_fst]
          _ = (πP' ≫ h) ≫ pullback.fst fQ fQ := (Category.assoc _ _ _).symm
          _ = (pullback.snd h r ≫ r) ≫ pullback.fst fQ fQ := by rw [pullback.condition]
          _ = pullback.snd h r ≫ r ≫ pullback.fst fQ fQ := Category.assoc _ _ _
          _ = pullback.snd h r ≫ r₁ := by rw [pullback.lift_fst]
      have h2 : πP' ≫ u₂ = pullback.snd h r ≫ r₂ := by
        calc πP' ≫ u₂ = πP' ≫ h ≫ pullback.snd fQ fQ := by rw [pullback.lift_snd]
          _ = (πP' ≫ h) ≫ pullback.snd fQ fQ := (Category.assoc _ _ _).symm
          _ = (pullback.snd h r ≫ r) ≫ pullback.snd fQ fQ := by rw [pullback.condition]
          _ = pullback.snd h r ≫ r ≫ pullback.snd fQ fQ := Category.assoc _ _ _
          _ = pullback.snd h r ≫ r₂ := by rw [pullback.lift_snd]
      rw [h1, h2, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hrQ_pb.w]
    have hP'_t_eq : yoneda.map (πP' ≫ πT) ≫ t₁ = yoneda.map (πP' ≫ πT) ≫ t₂ := by
      rw [← hs₁_rW, ← hs₂_rW]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rW) hP'_s_eq).trans (Category.assoc _ _ _))
    let α : yoneda.obj P' ⟶ P := pullback.lift (yoneda.map (πP' ≫ πT) ≫ t₁) (yoneda.map (πP' ≫ πT)) (by
      apply pullback.hom_ext
      · change ((yoneda.map (πP' ≫ πT) ≫ t₁) ≫ pullback.lift (𝟙 W.obj) (𝟙 W.obj) rfl) ≫
            pullback.fst p.hom p.hom =
          (yoneda.map (πP' ≫ πT) ≫ t) ≫ pullback.fst p.hom p.hom
        rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc]
      · change ((yoneda.map (πP' ≫ πT) ≫ t₁) ≫ pullback.lift (𝟙 W.obj) (𝟙 W.obj) rfl) ≫
            pullback.snd p.hom p.hom =
          (yoneda.map (πP' ≫ πT) ≫ t) ≫ pullback.snd p.hom p.hom
        rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc]
        exact hP'_t_eq)
    have hα_p₂ : α ≫ p₂ = yoneda.map (πP' ≫ πT) := pullback.lift_snd _ _ _
    have hα_p₁ : α ≫ p₁ = yoneda.map (πP' ≫ πT) ≫ t₁ := pullback.lift_fst _ _ _
    -- Show `P' ⟶ P` is the pullback of `T' ⟶ T` along `p₂ : P ⟶ T`.
    have hP'_pb : IsPullback (yoneda.map πP') α (yoneda.map πT) p₂ := by
      have hcomm : yoneda.map πP' ≫ yoneda.map πT = α ≫ p₂ := by
        rw [hα_p₂, yoneda.map_comp πP' πT]
      have hQQ_pb : IsPullback (yoneda.map (pullback.fst fQ fQ)) (yoneda.map (pullback.snd fQ fQ))
          (yoneda.map fQ) (yoneda.map fQ) :=
        (IsPullback.of_hasPullback fQ fQ).map yoneda
      have hP'sch_pb : IsPullback (yoneda.map πP') (yoneda.map (pullback.snd h r))
          (yoneda.map h) (yoneda.map r) :=
        (IsPullback.of_hasPullback h r).map yoneda
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm ?_ ?_ ?_ ?_)
      · intro s
        have hs_t : s.snd ≫ p₂ ≫ t₁ = s.snd ≫ p₂ ≫ t₂ := by
          have h1 : (s.snd ≫ p₁) ≫ Δ.hom ≫ pullback.fst p.hom p.hom =
              (s.snd ≫ p₂) ≫ t ≫ pullback.fst p.hom p.hom := by
            rw [Category.assoc, Category.assoc, ← Category.assoc p₁, ← Category.assoc p₂,
              pullback.condition]
          have h2 : (s.snd ≫ p₁) ≫ Δ.hom ≫ pullback.snd p.hom p.hom =
              (s.snd ≫ p₂) ≫ t ≫ pullback.snd p.hom p.hom := by
            rw [Category.assoc, Category.assoc, ← Category.assoc p₁, ← Category.assoc p₂,
              pullback.condition]
          have h1' : s.snd ≫ p₁ = s.snd ≫ p₂ ≫ t₁ := by
            simpa only [Δ, t₁, ObjectProperty.homMk, pullback.lift_fst, Category.comp_id,
              Category.assoc] using h1
          have h2' : s.snd ≫ p₁ = s.snd ≫ p₂ ≫ t₂ := by
            simpa only [Δ, t₂, ObjectProperty.homMk, pullback.lift_snd, Category.comp_id,
              Category.assoc] using h2
          exact h1'.symm.trans h2'
        have hs_s : s.snd ≫ p₂ ≫ s₁ = s.snd ≫ p₂ ≫ s₂ := by
          apply hrPB.hom_ext
          · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs₁_rW, hs₂_rW]
            exact hs_t
          · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs₁_q, hs₂_q]
        have hs_aQ : (s.fst ≫ yoneda.map u₁) ≫ aQ = (s.fst ≫ yoneda.map u₂) ≫ aQ := by
          rw [Category.assoc, hu₁_aQ, Category.assoc, hu₂_aQ, ← Category.assoc, ← Category.assoc,
            s.condition, Category.assoc, Category.assoc, hs_s]
        let k : s.pt ⟶ yoneda.obj RQ := hrQ_pb.lift (s.fst ≫ yoneda.map u₁) (s.fst ≫ yoneda.map u₂) hs_aQ
        have hk_hr : s.fst ≫ yoneda.map h = k ≫ yoneda.map r := by
          apply hQQ_pb.hom_ext
          · rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
              pullback.lift_fst, pullback.lift_fst]
            exact (hrQ_pb.lift_fst _ _ _).symm
          · rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
              pullback.lift_snd, pullback.lift_snd]
            exact (hrQ_pb.lift_snd _ _ _).symm
        exact hP'sch_pb.lift s.fst k hk_hr
      · intro s
        exact hP'sch_pb.lift_fst _ _ _
      · intro s
        apply pullback.hom_ext
        · rw [Category.assoc, hα_p₁, yoneda.map_comp πP' πT, ← Category.assoc,
            ← Category.assoc _ (yoneda.map πP'), hP'sch_pb.lift_fst, Category.assoc,
            ← Category.assoc s.fst, s.condition, Category.assoc]
          have h1 : (s.snd ≫ p₁) ≫ Δ.hom ≫ pullback.fst p.hom p.hom =
              (s.snd ≫ p₂) ≫ t ≫ pullback.fst p.hom p.hom := by
            rw [Category.assoc, Category.assoc, ← Category.assoc p₁, ← Category.assoc p₂,
              pullback.condition]
          simpa only [p₁, Δ, t₁, ObjectProperty.homMk, pullback.lift_fst, Category.comp_id,
            Category.assoc] using h1.symm
        · rw [Category.assoc, hα_p₂, yoneda.map_comp πP' πT, ← Category.assoc,
            hP'sch_pb.lift_fst, s.condition]
      · intro s m hm₁ hm₂
        apply hP'sch_pb.hom_ext
        · rw [hP'sch_pb.lift_fst]
          exact hm₁
        · rw [hP'sch_pb.lift_snd]
          apply hrQ_pb.hom_ext
          · rw [hrQ_pb.lift_fst, Category.assoc, ← yoneda.map_comp]
            have h1 : pullback.snd h r ≫ r₁ = πP' ≫ u₁ := by
              calc pullback.snd h r ≫ r₁ = pullback.snd h r ≫ r ≫ pullback.fst fQ fQ := by
                    rw [pullback.lift_fst]
                _ = (pullback.snd h r ≫ r) ≫ pullback.fst fQ fQ := (Category.assoc _ _ _).symm
                _ = (πP' ≫ h) ≫ pullback.fst fQ fQ := by rw [← pullback.condition]
                _ = πP' ≫ h ≫ pullback.fst fQ fQ := Category.assoc _ _ _
                _ = πP' ≫ u₁ := by rw [pullback.lift_fst]
            rw [h1, yoneda.map_comp πP' u₁, ← Category.assoc, hm₁]
          · rw [hrQ_pb.lift_snd, Category.assoc, ← yoneda.map_comp]
            have h2 : pullback.snd h r ≫ r₂ = πP' ≫ u₂ := by
              calc pullback.snd h r ≫ r₂ = pullback.snd h r ≫ r ≫ pullback.snd fQ fQ := by
                    rw [pullback.lift_snd]
                _ = (pullback.snd h r ≫ r) ≫ pullback.snd fQ fQ := (Category.assoc _ _ _).symm
                _ = (πP' ≫ h) ≫ pullback.snd fQ fQ := by rw [← pullback.condition]
                _ = πP' ≫ h ≫ pullback.snd fQ fQ := Category.assoc _ _ _
                _ = πP' ≫ u₂ := by rw [pullback.lift_snd]
            rw [h2, yoneda.map_comp πP' u₂, ← Category.assoc, hm₁]
    have hπT_atlas : EtaleAtlas (yoneda.map πT) :=
      (etaleAtlas_yoneda_map_iff πT).2 ⟨hπT_et, hπT_surj⟩
    have hα_atlas : EtaleAtlas α :=
      ⟨(MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hP'_pb hπT_atlas.etale,
        (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hP'_pb
          hπT_atlas.surjective⟩
    refine ⟨⟨P', α, hα_atlas⟩, ?_⟩
    have hpre : yoneda.preimage (α ≫ p₂) = πP' ≫ πT := by
      rw [hα_p₂]
      exact yoneda.preimage_map (πP' ≫ πT)
    rw [hpre]
    exact hπP'T_et
  constructor
  intro U
  let n := U.obj.right
  -- Helper constructor for an object in the comma category at level `n` with indexing map `𝟙 n`.
  let mkLevel (W : AlgSpace.{u}) (pW : W ⟶ Y.obj n) (hpW : IsEtaleSpaceHom pW)
      (gW : U.obj.left.obj ⟶ W.obj) (hgW : gW ≫ pW.hom = U.obj.hom.hom ≫ (a.app n).hom) :
      StructuredArrow U (pullbackFunctor a) :=
    let V' : SimplicialSpaceEtaleSite Y := ⟨⟨W, n, pW⟩, hpW⟩
    StructuredArrow.mk (ObjectProperty.homMk {
      left := ObjectProperty.homMk (pullback.lift U.obj.hom.hom gW hgW.symm)
      right := 𝟙 n
      w := by
        apply ObjectProperty.hom_ext
        change pullback.lift U.obj.hom.hom gW hgW.symm ≫ pullback.fst _ _ =
          U.obj.hom.hom ≫ (X.map (𝟙 n)).hom
        rw [pullback.lift_fst, X.map_id]
        exact (Category.comp_id _).symm
    } : U ⟶ (pullbackFunctor a).obj V')
  -- Helper morphism between two `mkLevel` objects from an algebraic-space map over `Y.obj n`.
  let mkLevelHom : ∀ {W₁ W₂ : AlgSpace.{u}} {p₁ : W₁ ⟶ Y.obj n} {p₂ : W₂ ⟶ Y.obj n}
      {hp₁ : IsEtaleSpaceHom p₁} {hp₂ : IsEtaleSpaceHom p₂}
      {g₁ : U.obj.left.obj ⟶ W₁.obj} {g₂ : U.obj.left.obj ⟶ W₂.obj}
      {hg₁ : g₁ ≫ p₁.hom = U.obj.hom.hom ≫ (a.app n).hom}
      {hg₂ : g₂ ≫ p₂.hom = U.obj.hom.hom ≫ (a.app n).hom}
      (e : W₁ ⟶ W₂) (he_p : e ≫ p₂ = p₁) (he_g : g₁ ≫ e.hom = g₂),
      mkLevel W₁ p₁ hp₁ g₁ hg₁ ⟶ mkLevel W₂ p₂ hp₂ g₂ hg₂ := by
    intro W₁ W₂ p₁ p₂ hp₁ hp₂ g₁ g₂ hg₁ hg₂ e he_p he_g
    let m : (mkLevel W₁ p₁ hp₁ g₁ hg₁).right ⟶ (mkLevel W₂ p₂ hp₂ g₂ hg₂).right :=
      ObjectProperty.homMk {
        left := e
        right := 𝟙 n
        w := by
          change e ≫ p₂ = p₁ ≫ Y.map (𝟙 n)
          rw [Y.map_id, Category.comp_id]
          exact he_p
      }
    refine StructuredArrow.homMk m ?_
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      apply pullback.hom_ext
      · have hm : ((pullbackFunctor a).map m).hom.left.hom ≫
            pullback.fst (a.app n).hom p₂.hom =
            pullback.fst (a.app n).hom p₁.hom ≫ (X.map (𝟙 n)).hom :=
          pullback.lift_fst _ _ _
        change pullback.lift U.obj.hom.hom g₁ hg₁.symm ≫
            ((pullbackFunctor a).map m).hom.left.hom ≫ pullback.fst (a.app n).hom p₂.hom =
          pullback.lift U.obj.hom.hom g₂ hg₂.symm ≫ pullback.fst (a.app n).hom p₂.hom
        have hx : U.obj.hom.hom ≫ (X.map (𝟙 n)).hom = U.obj.hom.hom := by
          rw [X.map_id]
          exact Category.comp_id _
        exact (congrArg (pullback.lift U.obj.hom.hom g₁ hg₁.symm ≫ ·) hm).trans
          ((pullback.lift_fst_assoc U.obj.hom.hom g₁ hg₁.symm _).trans
            (hx.trans (pullback.lift_fst _ _ _).symm))
      · have hm : ((pullbackFunctor a).map m).hom.left.hom ≫
            pullback.snd (a.app n).hom p₂.hom =
            pullback.snd (a.app n).hom p₁.hom ≫ e.hom :=
          pullback.lift_snd _ _ _
        change pullback.lift U.obj.hom.hom g₁ hg₁.symm ≫
            ((pullbackFunctor a).map m).hom.left.hom ≫ pullback.snd (a.app n).hom p₂.hom =
          pullback.lift U.obj.hom.hom g₂ hg₂.symm ≫ pullback.snd (a.app n).hom p₂.hom
        exact (congrArg (pullback.lift U.obj.hom.hom g₁ hg₁.symm ≫ ·) hm).trans
          ((pullback.lift_snd_assoc U.obj.hom.hom g₁ hg₁.symm _).trans
            (he_g.trans (pullback.lift_snd _ _ _).symm))
    · exact Category.comp_id (𝟙 n)
  -- Step 1: Nonempty
  have hNonempty : Nonempty (StructuredArrow U (pullbackFunctor a)) :=
    ⟨mkLevel (Y.obj n) (𝟙 (Y.obj n)) (isEtale_id (Y.obj n))
      (U.obj.hom.hom ≫ (a.app n).hom) (by simp)⟩
  -- Step 2a: Any object in the comma category is refined by a `mkLevel` object.
  have hToLevel : ∀ (A : StructuredArrow U (pullbackFunctor a)),
      let δ := A.hom.hom.right
      let W : AlgSpace.{u} := ⟨pullback (Y.map δ).hom A.right.obj.hom.hom,
        isAlgebraicSpace_pullback _ _ (Y.obj n).property A.right.obj.left.property
          (Y.obj A.right.obj.right).property⟩
      let pW : W ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ).hom A.right.obj.hom.hom)
      ∃ (hpW : IsEtaleSpaceHom pW) (gW : U.obj.left.obj ⟶ W.obj)
        (hgW : gW ≫ pW.hom = U.obj.hom.hom ≫ (a.app n).hom)
        (f : mkLevel W pW hpW gW hgW ⟶ A),
        f.right.hom.left.hom = pullback.snd (Y.map δ).hom A.right.obj.hom.hom ∧
        f.right.hom.right = δ ∧
        gW ≫ pullback.snd (Y.map δ).hom A.right.obj.hom.hom =
          A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom := by
    intro A δ W pW
    have hpW : IsEtaleSpaceHom pW :=
      isEtaleSpaceHom_of_isPullback_fst pW
        (ObjectProperty.homMk (pullback.snd (Y.map δ).hom A.right.obj.hom.hom) :
          W ⟶ A.right.obj.left)
        (Y.map δ) A.right.obj.hom (IsPullback.of_hasPullback _ _) A.right.property
    have hcomp : (U.obj.hom.hom ≫ (a.app n).hom) ≫ (Y.map δ).hom =
        (A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom) ≫
          A.right.obj.hom.hom := by
      have hnat : (X.map δ).hom ≫ (a.app A.right.obj.right).hom =
          (a.app n).hom ≫ (Y.map δ).hom :=
        congrArg InducedCategory.Hom.hom (a.naturality δ)
      have hw : A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
          U.obj.hom.hom ≫ (X.map δ).hom :=
        congrArg InducedCategory.Hom.hom A.hom.hom.w
      have h1 : U.obj.hom.hom ≫ (a.app n).hom ≫ (Y.map δ).hom =
          U.obj.hom.hom ≫ (X.map δ).hom ≫ (a.app A.right.obj.right).hom :=
        congrArg (U.obj.hom.hom ≫ ·) hnat.symm
      have h2 : (U.obj.hom.hom ≫ (X.map δ).hom) ≫ (a.app A.right.obj.right).hom =
          (A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom) ≫
            (a.app A.right.obj.right).hom :=
        congrArg (· ≫ (a.app A.right.obj.right).hom) hw.symm
      have h3 : A.hom.hom.left.hom ≫
          pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom ≫
            (a.app A.right.obj.right).hom =
          A.hom.hom.left.hom ≫
          pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom ≫ A.right.obj.hom.hom :=
        congrArg (A.hom.hom.left.hom ≫ ·) pullback.condition
      exact (Category.assoc _ _ _).trans (h1.trans ((Category.assoc _ _ _).symm.trans
        (h2.trans ((Category.assoc _ _ _).trans (h3.trans (Category.assoc _ _ _).symm)))))
    let gW : U.obj.left.obj ⟶ W.obj :=
      pullback.lift (U.obj.hom.hom ≫ (a.app n).hom)
        (A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom) hcomp
    have hgW : gW ≫ pW.hom = U.obj.hom.hom ≫ (a.app n).hom := pullback.lift_fst _ _ _
    let π : (⟨⟨W, n, pW⟩, hpW⟩ : SimplicialSpaceEtaleSite Y) ⟶ A.right := ObjectProperty.homMk {
      left := ObjectProperty.homMk (pullback.snd (Y.map δ).hom A.right.obj.hom.hom)
      right := δ
      w := by
        apply ObjectProperty.hom_ext
        exact pullback.condition.symm
    }
    let f : mkLevel W pW hpW gW hgW ⟶ A := StructuredArrow.homMk π (by
      apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · apply ObjectProperty.hom_ext
        apply pullback.hom_ext
        · have hw : A.hom.hom.left.hom ≫
              pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
              U.obj.hom.hom ≫ (X.map δ).hom :=
            congrArg InducedCategory.Hom.hom A.hom.hom.w
          have hm : ((pullbackFunctor a).map π).hom.left.hom ≫
              pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
              pullback.fst (a.app n).hom pW.hom ≫ (X.map δ).hom :=
            pullback.lift_fst _ _ _
          change pullback.lift U.obj.hom.hom gW hgW.symm ≫
              ((pullbackFunctor a).map π).hom.left.hom ≫
                pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
            A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom
          exact (congrArg (pullback.lift U.obj.hom.hom gW hgW.symm ≫ ·) hm).trans
            ((pullback.lift_fst_assoc U.obj.hom.hom gW hgW.symm _).trans hw.symm)
        · have hm : ((pullbackFunctor a).map π).hom.left.hom ≫
              pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom =
              pullback.snd (a.app n).hom pW.hom ≫ pullback.snd (Y.map δ).hom A.right.obj.hom.hom :=
            pullback.lift_snd _ _ _
          change pullback.lift U.obj.hom.hom gW hgW.symm ≫
              ((pullbackFunctor a).map π).hom.left.hom ≫
                pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom =
            A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom
          exact (congrArg (pullback.lift U.obj.hom.hom gW hgW.symm ≫ ·) hm).trans
            ((pullback.lift_snd_assoc U.obj.hom.hom gW hgW.symm _).trans (pullback.lift_snd _ _ _))
      · exact Category.id_comp δ)
    exact ⟨hpW, gW, hgW, f, rfl, rfl, pullback.lift_snd _ _ _⟩
  -- Step 2b: Any two objects in the comma category have a joint refinement.
  have hConeObjs : ∀ (A₁ A₂ : StructuredArrow U (pullbackFunctor a)),
      ∃ (W : StructuredArrow U (pullbackFunctor a)), Nonempty (W ⟶ A₁) ∧ Nonempty (W ⟶ A₂) := by
    intro A₁ A₂
    obtain ⟨hp₁, g₁, hg₁, f₁, -, -, -⟩ := hToLevel A₁
    obtain ⟨hp₂, g₂, hg₂, f₂, -, -, -⟩ := hToLevel A₂
    let δ₁ := A₁.hom.hom.right
    let δ₂ := A₂.hom.hom.right
    let W₁ : AlgSpace.{u} := ⟨pullback (Y.map δ₁).hom A₁.right.obj.hom.hom,
      isAlgebraicSpace_pullback _ _ (Y.obj n).property A₁.right.obj.left.property
        (Y.obj A₁.right.obj.right).property⟩
    let p₁ : W₁ ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ₁).hom A₁.right.obj.hom.hom)
    let W₂ : AlgSpace.{u} := ⟨pullback (Y.map δ₂).hom A₂.right.obj.hom.hom,
      isAlgebraicSpace_pullback _ _ (Y.obj n).property A₂.right.obj.left.property
        (Y.obj A₂.right.obj.right).property⟩
    let p₂ : W₂ ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ₂).hom A₂.right.obj.hom.hom)
    let W : AlgSpace.{u} := ⟨pullback p₁.hom p₂.hom,
      isAlgebraicSpace_pullback _ _ W₁.property W₂.property (Y.obj n).property⟩
    let q₁ : W ⟶ W₁ := ObjectProperty.homMk (pullback.fst p₁.hom p₂.hom)
    let q₂ : W ⟶ W₂ := ObjectProperty.homMk (pullback.snd p₁.hom p₂.hom)
    let pW : W ⟶ Y.obj n := q₁ ≫ p₁
    have hq₁ : IsEtaleSpaceHom q₁ :=
      isEtaleSpaceHom_of_isPullback_fst q₁ q₂ p₁ p₂ (IsPullback.of_hasPullback _ _) hp₂
    have hpW : IsEtaleSpaceHom pW := isEtaleSpaceHom_comp q₁ p₁ hq₁ hp₁
    let gW : U.obj.left.obj ⟶ W.obj := pullback.lift g₁ g₂ (hg₁.trans hg₂.symm)
    have hgW : gW ≫ pW.hom = U.obj.hom.hom ≫ (a.app n).hom := by
      change gW ≫ pullback.fst p₁.hom p₂.hom ≫ p₁.hom = _
      rw [pullback.lift_fst_assoc, hg₁]
    have hq₂p : q₂ ≫ p₂ = pW := by
      apply ObjectProperty.hom_ext
      exact pullback.condition.symm
    exact ⟨mkLevel W pW hpW gW hgW,
      ⟨mkLevelHom (hp₁ := hpW) (hp₂ := hp₁) (hg₁ := hgW) (hg₂ := hg₁)
        q₁ rfl (pullback.lift_fst _ _ _) ≫ f₁⟩,
      ⟨mkLevelHom (hp₁ := hpW) (hp₂ := hp₂) (hg₁ := hgW) (hg₂ := hg₂)
        q₂ hq₂p (pullback.lift_snd _ _ _) ≫ f₂⟩⟩
  -- Step 3: Equalizers in the comma category.
  have hConeMaps : ∀ {A₁ A₂ : StructuredArrow U (pullbackFunctor a)} (φ ψ : A₁ ⟶ A₂),
      ∃ (W : StructuredArrow U (pullbackFunctor a)) (h : W ⟶ A₁), h ≫ φ = h ≫ ψ := by
    intro A₁ A₂ φ ψ
    obtain ⟨hp₁, g₁, hg₁, f₁, hf₁_left, hf₁_right, hg₁_snd⟩ := hToLevel A₁
    let δ₁ := A₁.hom.hom.right
    let δ₂ := A₂.hom.hom.right
    let W₁ : AlgSpace.{u} := ⟨pullback (Y.map δ₁).hom A₁.right.obj.hom.hom,
      isAlgebraicSpace_pullback _ _ (Y.obj n).property A₁.right.obj.left.property
        (Y.obj A₁.right.obj.right).property⟩
    let p₁ : W₁ ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ₁).hom A₁.right.obj.hom.hom)
    let W₂ : AlgSpace.{u} := ⟨pullback (Y.map δ₂).hom A₂.right.obj.hom.hom,
      isAlgebraicSpace_pullback _ _ (Y.obj n).property A₂.right.obj.left.property
        (Y.obj A₂.right.obj.right).property⟩
    let p₂ : W₂ ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ₂).hom A₂.right.obj.hom.hom)
    have hp₂ : IsEtaleSpaceHom p₂ :=
      isEtaleSpaceHom_of_isPullback_fst p₂
        (ObjectProperty.homMk (pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom) :
          W₂ ⟶ A₂.right.obj.left)
        (Y.map δ₂) A₂.right.obj.hom (IsPullback.of_hasPullback _ _) A₂.right.property
    have hδ_φ : δ₁ ≫ φ.right.hom.right = δ₂ := by
      have hw := congrArg (fun k => k.hom.right) φ.w
      exact hw
    have hδ_ψ : δ₁ ≫ ψ.right.hom.right = δ₂ := by
      have hw := congrArg (fun k => k.hom.right) ψ.w
      exact hw
    have hφ_cond : p₁.hom ≫ (Y.map δ₂).hom =
        (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ φ.right.hom.left.hom) ≫
          A₂.right.obj.hom.hom := by
      have hw : φ.right.hom.left.hom ≫ A₂.right.obj.hom.hom =
          A₁.right.obj.hom.hom ≫ (Y.map φ.right.hom.right).hom :=
        congrArg InducedCategory.Hom.hom φ.right.hom.w
      have hY : (Y.map δ₂).hom = (Y.map δ₁).hom ≫ (Y.map φ.right.hom.right).hom :=
        congrArg InducedCategory.Hom.hom (hδ_φ ▸ Y.map_comp δ₁ φ.right.hom.right)
      have hc : p₁.hom ≫ (Y.map δ₁).hom =
          pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ A₁.right.obj.hom.hom :=
        pullback.condition
      exact (congrArg (p₁.hom ≫ ·) hY).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (Y.map φ.right.hom.right).hom) hc).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ·) hw.symm).trans
                (Category.assoc _ _ _).symm))))
    have hψ_cond : p₁.hom ≫ (Y.map δ₂).hom =
        (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ψ.right.hom.left.hom) ≫
          A₂.right.obj.hom.hom := by
      have hw : ψ.right.hom.left.hom ≫ A₂.right.obj.hom.hom =
          A₁.right.obj.hom.hom ≫ (Y.map ψ.right.hom.right).hom :=
        congrArg InducedCategory.Hom.hom ψ.right.hom.w
      have hY : (Y.map δ₂).hom = (Y.map δ₁).hom ≫ (Y.map ψ.right.hom.right).hom :=
        congrArg InducedCategory.Hom.hom (hδ_ψ ▸ Y.map_comp δ₁ ψ.right.hom.right)
      have hc : p₁.hom ≫ (Y.map δ₁).hom =
          pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ A₁.right.obj.hom.hom :=
        pullback.condition
      exact (congrArg (p₁.hom ≫ ·) hY).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (Y.map ψ.right.hom.right).hom) hc).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ·) hw.symm).trans
                (Category.assoc _ _ _).symm))))
    let φ' : W₁ ⟶ W₂ := ObjectProperty.homMk (pullback.lift p₁.hom
      (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ φ.right.hom.left.hom) hφ_cond)
    let ψ' : W₁ ⟶ W₂ := ObjectProperty.homMk (pullback.lift p₁.hom
      (pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ψ.right.hom.left.hom) hψ_cond)
    have hφ'p : φ'.hom ≫ p₂.hom = p₁.hom := pullback.lift_fst _ _ _
    have hψ'p : ψ'.hom ≫ p₂.hom = p₁.hom := pullback.lift_fst _ _ _
    have hg₁_eq : g₁ ≫ φ'.hom = g₁ ≫ ψ'.hom := by
      apply pullback.hom_ext
      · change g₁ ≫ φ'.hom ≫ p₂.hom = g₁ ≫ ψ'.hom ≫ p₂.hom
        rw [hφ'p, hψ'p]
      · have hφ_snd : A₁.hom.hom.left.hom ≫
            pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
            φ.right.hom.left.hom =
            A₂.hom.hom.left.hom ≫
              pullback.snd (a.app A₂.right.obj.right).hom A₂.right.obj.hom.hom := by
          have hw : A₁.hom.hom.left.hom ≫ ((pullbackFunctor a).map φ.right).hom.left.hom =
              A₂.hom.hom.left.hom :=
            congrArg (fun k => k.hom.left.hom) φ.w
          have hm : ((pullbackFunctor a).map φ.right).hom.left.hom ≫
              pullback.snd (a.app A₂.right.obj.right).hom A₂.right.obj.hom.hom =
              pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
                φ.right.hom.left.hom :=
            pullback.lift_snd _ _ _
          exact (congrArg (A₁.hom.hom.left.hom ≫ ·) hm.symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hw))
        have hψ_snd : A₁.hom.hom.left.hom ≫
            pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
            ψ.right.hom.left.hom =
            A₂.hom.hom.left.hom ≫
              pullback.snd (a.app A₂.right.obj.right).hom A₂.right.obj.hom.hom := by
          have hw : A₁.hom.hom.left.hom ≫ ((pullbackFunctor a).map ψ.right).hom.left.hom =
              A₂.hom.hom.left.hom :=
            congrArg (fun k => k.hom.left.hom) ψ.w
          have hm : ((pullbackFunctor a).map ψ.right).hom.left.hom ≫
              pullback.snd (a.app A₂.right.obj.right).hom A₂.right.obj.hom.hom =
              pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
                ψ.right.hom.left.hom :=
            pullback.lift_snd _ _ _
          exact (congrArg (A₁.hom.hom.left.hom ≫ ·) hm.symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hw))
        have hφ_l : φ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom =
            pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ φ.right.hom.left.hom :=
          pullback.lift_snd _ _ _
        have hψ_l : ψ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom =
            pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ψ.right.hom.left.hom :=
          pullback.lift_snd _ _ _
        calc g₁ ≫ φ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom
            = g₁ ≫ pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ φ.right.hom.left.hom :=
              congrArg (g₁ ≫ ·) hφ_l
          _ = (g₁ ≫ pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom) ≫ φ.right.hom.left.hom :=
              (Category.assoc _ _ _).symm
          _ = (A₁.hom.hom.left.hom ≫
                pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom) ≫
              φ.right.hom.left.hom := congrArg (· ≫ φ.right.hom.left.hom) hg₁_snd
          _ = A₁.hom.hom.left.hom ≫
              pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
              φ.right.hom.left.hom := Category.assoc _ _ _
          _ = A₂.hom.hom.left.hom ≫
              pullback.snd (a.app A₂.right.obj.right).hom A₂.right.obj.hom.hom := hφ_snd
          _ = A₁.hom.hom.left.hom ≫
              pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom ≫
              ψ.right.hom.left.hom := hψ_snd.symm
          _ = (A₁.hom.hom.left.hom ≫
                pullback.snd (a.app A₁.right.obj.right).hom A₁.right.obj.hom.hom) ≫
              ψ.right.hom.left.hom := (Category.assoc _ _ _).symm
          _ = (g₁ ≫ pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom) ≫ ψ.right.hom.left.hom :=
              congrArg (· ≫ ψ.right.hom.left.hom) hg₁_snd.symm
          _ = g₁ ≫ pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ψ.right.hom.left.hom :=
              Category.assoc _ _ _
          _ = g₁ ≫ ψ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom :=
              congrArg (g₁ ≫ ·) hψ_l.symm
    let W₂₂ : AlgSpace.{u} := ⟨pullback p₂.hom p₂.hom,
      isAlgebraicSpace_pullback p₂.hom p₂.hom W₂.property W₂.property (Y.obj n).property⟩
    let Δ : W₂ ⟶ W₂₂ := ObjectProperty.homMk (pullback.lift (𝟙 W₂.obj) (𝟙 W₂.obj) rfl)
    let pair : W₁ ⟶ W₂₂ := ObjectProperty.homMk (pullback.lift φ'.hom ψ'.hom (hφ'p.trans hψ'p.symm))
    let E : AlgSpace.{u} := ⟨pullback pair.hom Δ.hom,
      isAlgebraicSpace_pullback pair.hom Δ.hom W₁.property W₂.property W₂₂.property⟩
    let e : E ⟶ W₁ := ObjectProperty.homMk (pullback.fst pair.hom Δ.hom)
    have he : IsEtaleSpaceHom e :=
      isEtaleSpaceHom_of_isPullback_fst e
        (ObjectProperty.homMk (pullback.snd pair.hom Δ.hom) : E ⟶ W₂)
        pair Δ (IsPullback.of_hasPullback _ _) (isEtale_diag p₂ hp₂)
    have he_eq : e.hom ≫ φ'.hom = e.hom ≫ ψ'.hom := by
      have h1 : e.hom ≫ pair.hom ≫ pullback.fst p₂.hom p₂.hom =
          pullback.snd pair.hom Δ.hom ≫ Δ.hom ≫ pullback.fst p₂.hom p₂.hom := by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pullback.fst p₂.hom p₂.hom) (pullback.condition (f := pair.hom) (g := Δ.hom))
      have h2 : e.hom ≫ pair.hom ≫ pullback.snd p₂.hom p₂.hom =
          pullback.snd pair.hom Δ.hom ≫ Δ.hom ≫ pullback.snd p₂.hom p₂.hom := by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pullback.snd p₂.hom p₂.hom) (pullback.condition (f := pair.hom) (g := Δ.hom))
      have h1' : e.hom ≫ φ'.hom = pullback.snd pair.hom Δ.hom := by
        simpa only [pair, Δ, ObjectProperty.homMk, pullback.lift_fst, Category.comp_id] using h1
      have h2' : e.hom ≫ ψ'.hom = pullback.snd pair.hom Δ.hom := by
        simpa only [pair, Δ, ObjectProperty.homMk, pullback.lift_snd, Category.comp_id] using h2
      exact h1'.trans h2'.symm
    let pE : E ⟶ Y.obj n := e ≫ p₁
    have hpE : IsEtaleSpaceHom pE := isEtaleSpaceHom_comp e p₁ he hp₁
    let gE : U.obj.left.obj ⟶ E.obj :=
      pullback.lift g₁ (g₁ ≫ φ'.hom) (by
        apply pullback.hom_ext
        · change (g₁ ≫ pullback.lift φ'.hom ψ'.hom _) ≫ pullback.fst _ _ =
            ((g₁ ≫ φ'.hom) ≫ pullback.lift (𝟙 _) (𝟙 _) _) ≫ pullback.fst _ _
          rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
        · change (g₁ ≫ pullback.lift φ'.hom ψ'.hom _) ≫ pullback.snd _ _ =
            ((g₁ ≫ φ'.hom) ≫ pullback.lift (𝟙 _) (𝟙 _) _) ≫ pullback.snd _ _
          rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
          exact hg₁_eq.symm)
    have hgE : gE ≫ pE.hom = U.obj.hom.hom ≫ (a.app n).hom := by
      change gE ≫ pullback.fst pair.hom Δ.hom ≫ p₁.hom = _
      rw [pullback.lift_fst_assoc, hg₁]
    let h : mkLevel E pE hpE gE hgE ⟶ A₁ :=
      mkLevelHom (hp₁ := hpE) (hp₂ := hp₁) (hg₁ := hgE) (hg₂ := hg₁)
        e rfl (pullback.lift_fst _ _ _) ≫ f₁
    refine ⟨mkLevel E pE hpE gE hgE, h, ?_⟩
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      change (e.hom ≫ f₁.right.hom.left.hom) ≫ φ.right.hom.left.hom =
        (e.hom ≫ f₁.right.hom.left.hom) ≫ ψ.right.hom.left.hom
      rw [hf₁_left, Category.assoc, Category.assoc]
      have hφ_l : φ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom =
          pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ φ.right.hom.left.hom :=
        pullback.lift_snd _ _ _
      have hψ_l : ψ'.hom ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom =
          pullback.snd (Y.map δ₁).hom A₁.right.obj.hom.hom ≫ ψ.right.hom.left.hom :=
        pullback.lift_snd _ _ _
      exact (congrArg (e.hom ≫ ·) hφ_l.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.snd (Y.map δ₂).hom A₂.right.obj.hom.hom) he_eq).trans
            ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hψ_l))))
    · change (𝟙 n ≫ f₁.right.hom.right) ≫ φ.right.hom.right =
        (𝟙 n ≫ f₁.right.hom.right) ≫ ψ.right.hom.right
      rw [Category.id_comp, hf₁_right]
      exact hδ_φ.trans hδ_ψ.symm
  exact @IsCofiltered.mk _ _
    { cone_objs := fun A₁ A₂ => by
        obtain ⟨W, ⟨f₁⟩, ⟨f₂⟩⟩ := hConeObjs A₁ A₂
        exact ⟨W, f₁, f₂, trivial⟩
      cone_maps := fun {A₁ A₂} φ ψ => hConeMaps φ ψ }
    hNonempty

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite

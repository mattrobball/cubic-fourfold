module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

theorem isSeparatedHom_of_pullback_snd_smooth_surjective
    {F : SchemePresheaf.{0}} {T T' : Scheme.{0}} (hF : RepresentableDiagonal F)
    {q : F ⟶ CategoryTheory.yoneda.obj T} (e : T' ⟶ T) [Smooth e] (hes : Surjective e)
    (h : IsSeparatedHom (pullback.snd q (yoneda.map e))) : IsSeparatedHom q := by
  haveI := hes
  have hCI' := (isSeparatedHom_iff _).mp h
  have hfδ : yoneda.relativelyRepresentable (pullback.diagonal q) := by
    intro W g
    obtain ⟨Z, sndZ, fstZ, hpb⟩ := representableDiagonal_iff_diag.mp hF (g ≫ prod.lift (pullback.fst q q) (pullback.snd q q))
    refine ⟨Z, sndZ, fstZ, ?_⟩
    have hdiag : pullback.diagonal q ≫ prod.lift (pullback.fst q q) (pullback.snd q q) =
        Limits.diag F := by
      apply prod.hom_ext <;> simp [pullback.diagonal, Limits.diag]
    rw [← hdiag] at hpb
    have hright : IsPullback g (𝟙 (CategoryTheory.yoneda.obj W))
        (prod.lift (pullback.fst q q) (pullback.snd q q))
        (g ≫ prod.lift (pullback.fst q q) (pullback.snd q q)) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp) (fun s => s.snd) ?_ ?_ ?_)
      · intro s
        apply pullback.hom_ext
        · have hw := congrArg (· ≫ prod.fst) s.condition
          simp only [Category.assoc, prod.lift_fst] at hw ⊢
          exact hw.symm
        · have hw := congrArg (· ≫ prod.snd) s.condition
          simp only [Category.assoc, prod.lift_snd] at hw ⊢
          exact hw.symm
      · intro s
        simp
      · intro s m _ hm2
        simpa using hm2
    have hp : fstZ ≫ pullback.diagonal q = yoneda.map sndZ ≫ g := by
      apply pullback.hom_ext
      · have hw := congrArg (· ≫ prod.fst) hpb.w
        simp only [Category.assoc, prod.lift_fst] at hw ⊢
        exact hw
      · have hw := congrArg (· ≫ prod.snd) hpb.w
        simp only [Category.assoc, prod.lift_snd] at hw ⊢
        exact hw
    exact IsPullback.of_bot hpb hp hright
  haveI : MorphismProperty.DescendsAlong (@AlgebraicGeometry.IsClosedImmersion.{0})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation) :=
    CategoryTheory.MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  rw [isSeparatedHom_iff]
  refine MorphismProperty.relative_of_descendsAlong (Q := @AlgebraicGeometry.Surjective.{0} ⊓ @AlgebraicGeometry.Flat.{0} ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation.{0}) hfδ ?_
  intro W g
  set s : W ⟶ T := yoneda.preimage (g ≫ pullback.fst q q ≫ q) with hs
  have hseq : yoneda.map s = g ≫ pullback.fst q q ≫ q := by simp [hs]
  refine ⟨pullback s e, pullback.fst s e, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · have hαFcond :
        (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.fst q q) ≫ q =
          yoneda.map (pullback.snd s e) ≫ yoneda.map e := by
      calc (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.fst q q) ≫ q
          = yoneda.map (pullback.fst s e) ≫ (g ≫ pullback.fst q q ≫ q) := by
            simp only [Category.assoc]
        _ = yoneda.map (pullback.fst s e) ≫ yoneda.map s := by rw [← hseq]
        _ = yoneda.map (pullback.fst s e ≫ s) := by rw [← Functor.map_comp]
        _ = yoneda.map (pullback.snd s e ≫ e) := by rw [pullback.condition]
        _ = yoneda.map (pullback.snd s e) ≫ yoneda.map e := by rw [Functor.map_comp]
    set αF : CategoryTheory.yoneda.obj (pullback s e) ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.fst q q)
        (yoneda.map (pullback.snd s e)) hαFcond with hαFdef
    have hseq2 : yoneda.map s = g ≫ pullback.snd q q ≫ q := by
      rw [hseq]
      simp only [Category.assoc, pullback.condition]
    have hαFcond2 :
        (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.snd q q) ≫ q =
          yoneda.map (pullback.snd s e) ≫ yoneda.map e := by
      calc (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.snd q q) ≫ q
          = yoneda.map (pullback.fst s e) ≫ (g ≫ pullback.snd q q ≫ q) := by
            simp only [Category.assoc]
        _ = yoneda.map (pullback.fst s e) ≫ yoneda.map s := by rw [← hseq2]
        _ = yoneda.map (pullback.fst s e ≫ s) := by rw [← Functor.map_comp]
        _ = yoneda.map (pullback.snd s e ≫ e) := by rw [pullback.condition]
        _ = yoneda.map (pullback.snd s e) ≫ yoneda.map e := by rw [Functor.map_comp]
    set αF₂ : CategoryTheory.yoneda.obj (pullback s e) ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.snd q q)
        (yoneda.map (pullback.snd s e)) hαFcond2 with hαF₂def
    set g' : CategoryTheory.yoneda.obj (pullback s e) ⟶
        pullback (pullback.snd q (yoneda.map e)) (pullback.snd q (yoneda.map e)) :=
      pullback.lift αF αF₂ (by simp [hαFdef, hαF₂def]) with hg'def
    set σ : pullback (pullback.snd q (yoneda.map e)) (pullback.snd q (yoneda.map e)) ⟶
        pullback q q :=
      pullback.map _ _ q q (pullback.fst q (yoneda.map e)) (pullback.fst q (yoneda.map e))
        (yoneda.map e) (by simp [pullback.condition]) (by simp [pullback.condition]) with hσdef
    have hM : IsPullback (pullback.fst q (yoneda.map e))
        (pullback.diagonal (pullback.snd q (yoneda.map e))) (pullback.diagonal q) σ := by
      have htfst : ∀ t : PullbackCone (pullback.diagonal q) σ,
          (t.snd ≫ pullback.fst _ _) ≫ pullback.fst q (yoneda.map e) = t.fst := by
        intro t
        calc (t.snd ≫ pullback.fst _ _) ≫ pullback.fst q (yoneda.map e)
            = (t.snd ≫ σ) ≫ pullback.fst q q := by simp [hσdef, Category.assoc]
          _ = (t.fst ≫ pullback.diagonal q) ≫ pullback.fst q q :=
              congrArg (· ≫ pullback.fst q q) t.condition.symm
          _ = t.fst := by simp [pullback.diagonal]
      have htsnd : ∀ t : PullbackCone (pullback.diagonal q) σ,
          (t.snd ≫ pullback.snd _ _) ≫ pullback.fst q (yoneda.map e) = t.fst := by
        intro t
        calc (t.snd ≫ pullback.snd _ _) ≫ pullback.fst q (yoneda.map e)
            = (t.snd ≫ σ) ≫ pullback.snd q q := by simp [hσdef, Category.assoc]
          _ = (t.fst ≫ pullback.diagonal q) ≫ pullback.snd q q :=
              congrArg (· ≫ pullback.snd q q) t.condition.symm
          _ = t.fst := by simp [pullback.diagonal]
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk ?_ (fun t => t.snd ≫ pullback.fst _ _) ?_ ?_ ?_)
      · apply pullback.hom_ext <;> simp [hσdef, pullback.diagonal, pullback.map]
      · intro t
        exact htfst t
      · intro t
        apply pullback.hom_ext
        · simp [pullback.diagonal]
        · have h1 : t.snd ≫ pullback.fst _ _ = t.snd ≫ pullback.snd _ _ := by
            apply pullback.hom_ext
            · exact (htfst t).trans (htsnd t).symm
            · rw [Category.assoc, Category.assoc, pullback.condition]
          change (t.snd ≫ pullback.fst _ _) ≫
              pullback.diagonal (pullback.snd q (yoneda.map e)) ≫
                pullback.snd (pullback.snd q (yoneda.map e)) (pullback.snd q (yoneda.map e)) =
            t.snd ≫ pullback.snd _ _
          simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact h1
      · intro t m hm1 hm2
        calc m = (m ≫ pullback.diagonal (pullback.snd q (yoneda.map e))) ≫
              pullback.fst (pullback.snd q (yoneda.map e)) (pullback.snd q (yoneda.map e)) := by
              simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
          _ = t.snd ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) hm2
    have hσg' : g' ≫ σ = yoneda.map (pullback.fst s e) ≫ g := by
      apply pullback.hom_ext <;> simp [hg'def, hαFdef, hαF₂def, hσdef, pullback.map, Category.assoc]
    have houter := (hCI'.rep.isPullback g').paste_horiz hM
    rw [hσg'] at houter
    set eZ := (hfδ.isPullback (yoneda.map (pullback.fst s e) ≫ g)).isoPullback.trans
      houter.isoPullback.symm with heZdef
    have hsndz : eZ.hom ≫ yoneda.map (hCI'.rep.snd g') =
        yoneda.map (hfδ.snd (yoneda.map (pullback.fst s e) ≫ g)) := by
      have h1 := (hfδ.isPullback (yoneda.map (pullback.fst s e) ≫ g)).isoPullback_hom_snd
      have h2 := houter.isoPullback_hom_snd
      have hinv : houter.isoPullback.inv ≫ yoneda.map (hCI'.rep.snd g') =
          pullback.snd (pullback.diagonal q) (yoneda.map (pullback.fst s e) ≫ g) := by
        calc houter.isoPullback.inv ≫ yoneda.map (hCI'.rep.snd g')
            = houter.isoPullback.inv ≫ (houter.isoPullback.hom ≫
                pullback.snd (pullback.diagonal q) (yoneda.map (pullback.fst s e) ≫ g)) :=
              congrArg _ h2.symm
          _ = pullback.snd (pullback.diagonal q) (yoneda.map (pullback.fst s e) ≫ g) :=
              Iso.inv_hom_id_assoc _ _
      calc eZ.hom ≫ yoneda.map (hCI'.rep.snd g')
          = (hfδ.isPullback (yoneda.map (pullback.fst s e) ≫ g)).isoPullback.hom ≫
              (houter.isoPullback.inv ≫ yoneda.map (hCI'.rep.snd g')) := by
            simp [heZdef, Category.assoc]
        _ = (hfδ.isPullback (yoneda.map (pullback.fst s e) ≫ g)).isoPullback.hom ≫
              pullback.snd (pullback.diagonal q) (yoneda.map (pullback.fst s e) ≫ g) := by
            rw [hinv]
        _ = yoneda.map (hfδ.snd (yoneda.map (pullback.fst s e) ≫ g)) := h1
    let eZs : hfδ.pullback (yoneda.map (pullback.fst s e) ≫ g) ≅ hCI'.rep.pullback g' :=
      { hom := yoneda.preimage eZ.hom
        inv := yoneda.preimage eZ.inv
        hom_inv_id := by
          apply yoneda.map_injective
          simp only [Functor.map_comp, yoneda.map_preimage, heZdef, Iso.hom_inv_id,
            yoneda.map_id]
        inv_hom_id := by
          apply yoneda.map_injective
          simp only [Functor.map_comp, yoneda.map_preimage, heZdef, Iso.inv_hom_id,
            yoneda.map_id] }
    have hcomm : eZs.hom ≫ hCI'.rep.snd g' =
        hfδ.snd (yoneda.map (pullback.fst s e) ≫ g) ≫ 𝟙 _ := by
      apply yoneda.map_injective
      change yoneda.map (yoneda.preimage eZ.hom ≫ hCI'.rep.snd g') =
        yoneda.map (hfδ.snd (yoneda.map (pullback.fst s e) ≫ g) ≫ 𝟙 _)
      simp only [Functor.map_comp, yoneda.map_preimage, yoneda.map_id, Category.comp_id]
      exact hsndz
    exact (MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsClosedImmersion)
      (Arrow.isoMk eZs (Iso.refl _) hcomm)).mpr (hCI'.property_snd g')

/-- Quasi-compactness of a morphism onto a representable presheaf descends
along a smooth surjective base change. -/
theorem isQuasiCompactHom_of_pullback_snd_smooth_surjective
    {F : SchemePresheaf.{0}} {T T' : Scheme.{0}} {q : F ⟶ CategoryTheory.yoneda.obj T}
    (e : T' ⟶ T) [Smooth e] (hes : Surjective e)
    (h : IsQuasiCompactHom (pullback.snd q (yoneda.map e))) :
    IsQuasiCompactHom q := by
  haveI := hes
  intro V hV s
  haveI := hV
  set 𝒰 := (pullback s e).affineCover with h𝒰def
  set Uimg : 𝒰.I₀ → Set V := fun i => Set.range ⇑(𝒰.f i ≫ pullback.fst s e) with hUdef
  have hopen : ∀ i, IsOpen (Uimg i) := by
    intro i
    apply IsOpenMap.isOpen_range
    exact (pullback.fst s e).isOpenMap.comp ((𝒰.f i).isOpenEmbedding.isOpenMap)
  have hcover : ⋃ i, Uimg i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨w', hw'⟩ := (inferInstance : Surjective (pullback.fst s e)).surj p
    obtain ⟨w0, hw0⟩ := 𝒰.covers w'
    refine Set.mem_iUnion.mpr ⟨𝒰.idx w', w0, ?_⟩
    rw [Scheme.Hom.comp_apply, hw0, hw']
  obtain ⟨ι, hι⟩ := isCompact_univ.elim_finite_subcover Uimg hopen (by simp [hcover])
  set μ : ∀ i : 𝒰.I₀, pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)) ⟶ pullback q (yoneda.map s) := fun i =>
    pullback.map _ _ q (yoneda.map s) (pullback.fst q (yoneda.map e))
      (yoneda.map (𝒰.f i ≫ pullback.fst s e)) (yoneda.map e)
      (by simp [pullback.condition])
      (by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [Category.assoc, Category.assoc, pullback.condition]) with hμdef
  have hμsnd : ∀ i : 𝒰.I₀, μ i ≫ pullback.snd q (yoneda.map s) =
      pullback.snd (pullback.snd q (yoneda.map e)) (yoneda.map (𝒰.f i ≫ pullback.snd s e)) ≫
        yoneda.map (𝒰.f i ≫ pullback.fst s e) := by
    intro i
    simp [hμdef, pullback.map]
  have hsurj : ∀ p : Points (pullback q (yoneda.map s)),
      ∃ i ∈ ι, ∃ y : Points (pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e))), Points.map (μ i) y = p := by
    intro p
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    obtain ⟨ptS⟩ : Nonempty a.S := (isSpecOfField_subsingleton a.isSpecOfField).2
    set xF : F.obj (op a.S) := (pullback.fst q (yoneda.map s)).app (op a.S) a.x with hxFdef
    set v : a.S ⟶ V := (pullback.snd q (yoneda.map s)).app (op a.S) a.x with hvdef
    have ha2 : q.app (op a.S) xF = (yoneda.map s).app (op a.S) v := by
      have h := congrArg (fun φ : pullback q (yoneda.map s) ⟶ CategoryTheory.yoneda.obj T =>
        φ.app (op a.S) a.x) (pullback.condition (f := q) (g := yoneda.map s))
      simpa [hxFdef, hvdef] using h
    have hptV : v ptS ∈ ⋃ i ∈ ι, Uimg i := hι (Set.mem_univ _)
    simp only [Set.mem_iUnion] at hptV
    obtain ⟨i, hiι, w0, hw0⟩ := hptV
    obtain ⟨L, hL, iL, wL, hwL⟩ :=
      exists_fieldPoint_lift a.isSpecOfField v w0 ⟨ptS, hw0⟩
    have hxcond : (yoneda.map iL ≫ yonedaEquiv.symm xF) ≫ q =
        yoneda.map (wL ≫ 𝒰.f i ≫ pullback.snd s e) ≫ yoneda.map e := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      calc q.app (op L) (F.map iL.op xF)
          = (CategoryTheory.yoneda.obj T).map iL.op (q.app (op a.S) xF) :=
            NatTrans.naturality_apply q iL.op xF
        _ = (CategoryTheory.yoneda.obj T).map iL.op ((yoneda.map s).app (op a.S) v) := by rw [ha2]
        _ = (yoneda.map s).app (op L) (iL ≫ v) := by
            simp [hvdef, NatTrans.naturality_apply]
        _ = (wL ≫ 𝒰.f i ≫ pullback.snd s e) ≫ e := by
            rw [← hwL]
            simp [Category.assoc, pullback.condition]
    set xL : CategoryTheory.yoneda.obj L ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map iL ≫ yonedaEquiv.symm xF)
        (yoneda.map (wL ≫ 𝒰.f i ≫ pullback.snd s e)) hxcond with hxLdef
    set yx : CategoryTheory.yoneda.obj L ⟶ pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)) :=
      pullback.lift xL (yoneda.map wL) (by
        apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hxLdef, pullback.lift_snd]
        simp [Category.assoc]) with hyxdef
    refine ⟨i, hiι, Points.mk ⟨L, hL, yonedaEquiv yx⟩, ?_⟩
    rw [Points.map_mk]
    apply points_mk_eq_iff.mpr
    refine ⟨L, hL, 𝟙 L, iL, ?_⟩
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ i).app (op L) (yonedaEquiv yx)))) ≫ pullback.fst q (yoneda.map s)
          = yx ≫ μ i ≫ pullback.fst q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map iL ≫ yonedaEquiv.symm xF := by
            simp [hyxdef, hxLdef, hμdef, pullback.map, Category.assoc]
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.fst q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hxFdef]
            exact (yonedaEquiv_symm_map iL.op xF).symm
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ i).app (op L) (yonedaEquiv yx)))) ≫ pullback.snd q (yoneda.map s)
          = yx ≫ μ i ≫ pullback.snd q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map (wL ≫ 𝒰.f i ≫ pullback.fst s e) := by
            simp [hyxdef, hμdef, pullback.map, Category.assoc]
        _ = yoneda.map iL ≫ yonedaEquiv.symm v := by
            calc yoneda.map (wL ≫ 𝒰.f i ≫ pullback.fst s e)
                = yoneda.map iL ≫ yoneda.map v := by rw [hwL, Functor.map_comp]
              _ = yoneda.map iL ≫ yonedaEquiv.symm v :=
                  congrArg _ ((yonedaEquiv.eq_symm_apply).mpr (yonedaEquiv_yoneda_map v))
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.snd q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hvdef]
            exact (yonedaEquiv_symm_map (F := CategoryTheory.yoneda.obj V) iL.op v).symm
  refine ⟨?_⟩
  rw [isCompact_iff_finite_subcover]
  intro ιU U hUo hcoverU
  have hchoice : ∀ i ∈ ι, ∃ t : Finset ιU, Set.univ ⊆
      ⋃ j ∈ t, (Points.map (μ i)) ⁻¹' U j := by
    intro i _
    have hcomp : CompactSpace (Points (pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)))) :=
      h _ (by infer_instance) _
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun j => (Points.map (μ i)) ⁻¹' U j)
      (fun j => (pointsMap_continuous _).isOpen_preimage _ (hUo j))
      (by
        intro y _
        have hy2 := hcoverU (Set.mem_univ (Points.map (μ i) y))
        simpa using hy2)
    exact ⟨t, ht⟩
  choose t ht using hchoice
  classical
  refine ⟨ι.biUnion (fun i => if h : i ∈ ι then t i h else ∅), ?_⟩
  intro p _
  obtain ⟨i, hiι, y, hy⟩ := hsurj p
  have hyU : y ∈ ⋃ j ∈ t i hiι, (Points.map (μ i)) ⁻¹' U j :=
    ht i hiι (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hyU
  obtain ⟨j, hjt, hjy⟩ := hyU
  have hjy' : Points.map (μ i) y ∈ U j := hjy
  rw [hy] at hjy'
  refine Set.mem_biUnion ?_ hjy'
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨i, hiι, ?_⟩
  simp only [dif_pos hiι]
  exact hjt

/-- HoldsViaSome locally finite type descends along a smooth surjective base
change, when the source presheaf is an algebraic space. -/
theorem holdsViaSome_lft_of_pullback_snd_smooth_surjective
    {F : SchemePresheaf.{0}} (hF : IsAlgebraicSpace F)
    {T T' : Scheme.{0}} {q : F ⟶ CategoryTheory.yoneda.obj T}
    (e : T' ⟶ T) [Smooth e] [Surjective e]
    (h : HoldsViaSome @LocallyOfFiniteType (pullback.snd q (yoneda.map e))) :
    HoldsViaSome @LocallyOfFiniteType q := by
  have hF' : IsAlgebraicSpace (pullback q (yoneda.map e)) :=
    isAlgebraicSpace_pullback q (yoneda.map e) hF
      (IsAlgebraicSpace.yoneda_obj T') (IsAlgebraicSpace.yoneda_obj T)
  apply (holdsViaSome_iff_holdsViaEvery
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hF q).mpr
  refine (holdsViaEvery_iff_forall (P := @LocallyOfFiniteType) q).mpr ?_
  intro π
  set f : π.U ⟶ T := yoneda.preimage (π.a ≫ q) with hfdef
  have hf : yoneda.map f = π.a ≫ q := by simp [hfdef]
  set U' := pullback f e with hU'def
  set a' : CategoryTheory.yoneda.obj U' ⟶ pullback q (yoneda.map e) :=
    pullback.lift (yoneda.map (pullback.fst f e) ≫ π.a) (yoneda.map (pullback.snd f e))
      (by rw [Category.assoc, ← hf, ← Functor.map_comp, pullback.condition,
        Functor.map_comp]) with ha'def
  have houter : IsPullback (yoneda.map (pullback.snd f e))
      (yoneda.map (pullback.fst f e)) (yoneda.map e) (π.a ≫ q) := by
    rw [← hf]
    exact ((IsPullback.of_hasPullback f e).map CategoryTheory.yoneda).flip
  have hright : IsPullback (pullback.snd q (yoneda.map e))
      (pullback.fst q (yoneda.map e)) (yoneda.map e) q :=
    (IsPullback.of_hasPullback q (yoneda.map e)).flip
  have hpaste : IsPullback (a' ≫ pullback.snd q (yoneda.map e))
      (yoneda.map (pullback.fst f e)) (yoneda.map e) (π.a ≫ q) := by
    rw [ha'def, pullback.lift_snd]
    exact houter
  have hleft : IsPullback (yoneda.map (pullback.fst f e)) a' π.a
      (pullback.fst q (yoneda.map e)) :=
    ((hright.paste_horiz_iff (by rw [ha'def, pullback.lift_fst])).mp hpaste).flip
  have hatlas' : EtaleAtlas a' := etaleAtlas_baseChange hleft π.isEtaleAtlas
  have key : LocallyOfFiniteType (yoneda.preimage (a' ≫ pullback.snd q (yoneda.map e))) :=
    (holdsViaEvery_iff_forall _).mp ((holdsViaSome_iff_holdsViaEvery
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hF' _).mp h) ⟨U', a', hatlas'⟩
  have hpre : yoneda.preimage (a' ≫ pullback.snd q (yoneda.map e)) =
      pullback.snd f e := by
    apply CategoryTheory.yoneda.map_injective
    rw [CategoryTheory.yoneda.map_preimage, ha'def, pullback.lift_snd]
  rw [hpre] at key
  haveI : LocallyOfFiniteType (pullback.snd f e) := key
  have hcomp : LocallyOfFiniteType (pullback.fst f e ≫ f) := by
    rw [pullback.condition]
    infer_instance
  exact lft_descends_along_flat_lfp_surjective (pullback.fst f e) f hcomp

/-- Separatedness transfers along an isomorphism of presheaves over the base. -/
theorem isSeparatedHom_of_iso {T : Scheme.{0}} {A₁ A₂ : SchemePresheaf.{0}}
    {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T} (e' : A₁ ≅ A₂)
    (he' : e'.hom ≫ q₂ = q₁) (h2 : IsSeparatedHom q₂) : IsSeparatedHom q₁ := by
  unfold IsSeparatedHom at *
  let pbIso : pullback q₁ q₁ ≅ pullback q₂ q₂ := asIso
    (pullback.map q₁ q₁ q₂ q₂ e'.hom e'.hom (𝟙 _) (by simpa using he'.symm)
      (by simpa using he'.symm))
  have hdiag : e'.hom ≫ pullback.diagonal q₂ = pullback.diagonal q₁ ≫ pbIso.hom := by
    apply pullback.hom_ext <;> simp [pbIso, pullback.map]
  have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion.{0})
      (F := CategoryTheory.yoneda)
  exact (MorphismProperty.arrow_mk_iso_iff
    (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0})
    (Arrow.isoMk e' pbIso hdiag)).mpr h2

/-- Quasi-compactness transfers along an isomorphism of presheaves over the base. -/
theorem isQuasiCompactHom_of_iso {T : Scheme.{0}} {A₁ A₂ : SchemePresheaf.{0}}
    {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T} (e' : A₁ ≅ A₂)
    (he' : e'.hom ≫ q₂ = q₁) (h2 : IsQuasiCompactHom q₂) : IsQuasiCompactHom q₁ := by
  have he'_inv : e'.inv ≫ q₁ = q₂ := by rw [← he']; simp
  unfold IsQuasiCompactHom at *
  intro V hV s'
  let pbIso : pullback q₂ (yoneda.map s') ≅ pullback q₁ (yoneda.map s') := asIso
    (pullback.map q₂ (yoneda.map s') q₁ (yoneda.map s') e'.inv (𝟙 _) (𝟙 _)
      (by simpa using he'_inv.symm) (by simp))
  exact @Homeomorph.compactSpace _ _ _ _ (h2 V hV s')
    (pointsMap_isHomeomorph pbIso.hom).homeomorph

/-- Local finite type on some étale presentation transfers along an isomorphism
of presheaves over the base. -/
theorem holdsViaSome_lft_of_iso {T : Scheme.{0}} {A₁ A₂ : SchemePresheaf.{0}}
    {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T} (e' : A₁ ≅ A₂)
    (he' : e'.hom ≫ q₂ = q₁) (h2 : HoldsViaSome @LocallyOfFiniteType q₂) :
    HoldsViaSome @LocallyOfFiniteType q₁ := by
  have he'_inv : e'.inv ≫ q₁ = q₂ := by rw [← he']; simp
  obtain ⟨π, hπ⟩ := h2
  refine ⟨⟨π.U, π.a ≫ e'.inv, π.isEtaleAtlas.comp_iso e'.symm⟩, ?_⟩
  simpa [Category.assoc, he'_inv] using hπ

end HodgeAtoms.Stack

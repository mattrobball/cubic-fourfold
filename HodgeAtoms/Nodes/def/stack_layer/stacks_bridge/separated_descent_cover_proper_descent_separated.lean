module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Separatedness of a morphism onto a representable presheaf descends along an étale surjective
base change, when the source presheaf has representable diagonal: the diagonal is a closed
immersion after base change, closed immersions descend along the étale surjective projections
of the test schemes, and representability of the diagonal descends from the absolute diagonal
by pullback pasting. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.proper_descent.separated"]
theorem isSeparatedHom_of_pullback_snd_etale_surjective {F : SchemePresheaf.{u}}
    {T T' : Scheme.{u}} (hF : RepresentableDiagonal F)
    {q : F ⟶ yoneda.obj T} (e : T' ⟶ T) (he : Etale e) (hes : Surjective e)
    (h : IsSeparatedHom (pullback.snd q (yoneda.map e))) : IsSeparatedHom q := by
  haveI := he
  haveI := hes
  have hCI' : MorphismProperty.presheaf @IsClosedImmersion
      (pullback.diagonal (pullback.snd q (yoneda.map e))) := h
  -- The relative diagonal is representable, by pasting with the absolute diagonal.
  have hfδ : yoneda.relativelyRepresentable (pullback.diagonal q) := by
    intro W g
    obtain ⟨Z, sndZ, fstZ, hpb⟩ := representableDiagonal_iff_diag.mp hF (g ≫ prod.lift (pullback.fst q q) (pullback.snd q q))
    refine ⟨Z, sndZ, fstZ, ?_⟩
    have hdiag : pullback.diagonal q ≫ prod.lift (pullback.fst q q) (pullback.snd q q) =
        Limits.diag F := by
      apply prod.hom_ext <;> simp [pullback.diagonal, Limits.diag]
    rw [← hdiag] at hpb
    have hright : IsPullback g (𝟙 (yoneda.obj W))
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
  haveI : MorphismProperty.DescendsAlong (@IsClosedImmersion.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    CategoryTheory.MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  show MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal q)
  refine MorphismProperty.relative_of_descendsAlong (Q := @Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) hfδ ?_
  intro W g
  set s : W ⟶ T := yoneda.preimage (g ≫ pullback.fst q q ≫ q) with hs
  have hseq : yoneda.map s = g ≫ pullback.fst q q ≫ q := by simp [hs]
  refine ⟨pullback s e, pullback.fst s e, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · -- The pulled-back diagonal base change is a closed immersion, by pasting.
    have hαFcond :
        (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.fst q q) ≫ q =
          yoneda.map (pullback.snd s e) ≫ yoneda.map e := by
      calc (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.fst q q) ≫ q
          = yoneda.map (pullback.fst s e) ≫ (g ≫ pullback.fst q q ≫ q) := by
            simp only [Category.assoc]
        _ = yoneda.map (pullback.fst s e) ≫ yoneda.map s := by rw [← hseq]
        _ = yoneda.map (pullback.fst s e ≫ s) := by rw [← Functor.map_comp]
        _ = yoneda.map (pullback.snd s e ≫ e) := by rw [pullback.condition]
        _ = yoneda.map (pullback.snd s e) ≫ yoneda.map e := by rw [Functor.map_comp]
    set αF : yoneda.obj (pullback s e) ⟶ pullback q (yoneda.map e) :=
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
    set αF₂ : yoneda.obj (pullback s e) ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map (pullback.fst s e) ≫ g ≫ pullback.snd q q)
        (yoneda.map (pullback.snd s e)) hαFcond2 with hαF₂def
    set g' : yoneda.obj (pullback s e) ⟶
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
    -- Transfer the closed immersion along the isomorphism of representing schemes.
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
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
      (Arrow.isoMk eZs (Iso.refl _) hcomm)).mpr (hCI'.property_snd g')

end HodgeAtoms.Stack

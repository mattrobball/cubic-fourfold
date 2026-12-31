module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover

/-! # Smoothness of an algebraic space over a scheme, and étale base change -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pullback of an étale presentation along a map of base schemes presents the pullback. -/
theorem exists_etalePresentation_pullback {F : SchemePresheaf.{u}} {T W : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (w : W ⟶ T) :
    ∃ (π' : EtalePresentation (pullback q (yoneda.map w))) (c : π'.U ⟶ π.U),
      IsPullback c (yoneda.preimage (π'.a ≫ pullback.snd q (yoneda.map w)))
        (yoneda.preimage (π.a ≫ q)) w := by
  let r : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have hr : yoneda.map r = π.a ≫ q := yoneda.map_preimage _
  have h0 : IsPullback (pullback.fst r w) (pullback.snd r w) r w := IsPullback.of_hasPullback r w
  have h1 := h0.map yoneda
  let a : yoneda.obj (pullback r w) ⟶ pullback q (yoneda.map w) :=
    pullback.lift (yoneda.map (pullback.fst r w) ≫ π.a) (yoneda.map (pullback.snd r w))
      (by rw [Category.assoc, ← hr, h1.w])
  have ha₁ : a ≫ pullback.fst _ _ = yoneda.map (pullback.fst r w) ≫ π.a := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd _ _ = yoneda.map (pullback.snd r w) := pullback.lift_snd _ _ _
  have hsq : IsPullback (yoneda.map (pullback.fst r w)) a π.a (pullback.fst q (yoneda.map w)) := by
    refine IsPullback.of_bot (?_ : IsPullback _ (a ≫ pullback.snd q (yoneda.map w)) (π.a ≫ q)
      (yoneda.map w)) ha₁.symm (IsPullback.of_hasPullback q (yoneda.map w))
    rw [ha₂, ← hr]
    exact h1
  have he := MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)
  have hj := MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)
  refine ⟨⟨pullback r w, a, ⟨he.of_isPullback hsq π.isEtaleAtlas.etale,
    hj.of_isPullback hsq π.isEtaleAtlas.surjective⟩⟩, pullback.fst r w, ?_⟩
  have h2 : yoneda.preimage (a ≫ pullback.snd q (yoneda.map w)) = pullback.snd r w := by
    rw [ha₂, yoneda.preimage_map]
  exact h2 ▸ h0

/-- Smoothness on an étale presentation is kept by change of the base scheme. -/
theorem holdsViaSome_smooth_pullback {F : SchemePresheaf.{u}} {T W : Scheme.{u}}
    {q : F ⟶ yoneda.obj T} (hq : HoldsViaSome @Smooth q) (w : W ⟶ T) :
    HoldsViaSome @Smooth (pullback.snd q (yoneda.map w)) := by
  obtain ⟨π, hπ⟩ := hq
  obtain ⟨π', c, hc⟩ := exists_etalePresentation_pullback q π w
  exact ⟨π', MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hc hπ⟩

/-- Smoothness on an étale presentation can be checked after pullback to the members of an étale
covering of the base scheme. -/
theorem holdsViaSome_smooth_of_etale_cover {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj T) {ι : Type u} (W : ι → Scheme.{u})
    (w : ∀ i, W i ⟶ T) (het : ∀ i, Etale (w i)) (hcov : ∀ t : T, ∃ i, t ∈ Set.range (w i))
    (h : ∀ i, HoldsViaSome @Smooth (pullback.snd q (yoneda.map (w i)))) :
    HoldsViaSome @Smooth q := by
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  let π : EtalePresentation F := ⟨U, a, ha⟩
  let r : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have key (i : ι) : ∃ (V : Scheme.{u}) (c : V ⟶ π.U) (d : V ⟶ W i),
      IsPullback c d r (w i) ∧ Smooth d := by
    obtain ⟨π', c, hc⟩ := exists_etalePresentation_pullback q π (w i)
    have hsp : IsAlgebraicSpace (pullback q (yoneda.map (w i))) :=
      isAlgebraicSpace_pullback q (yoneda.map (w i)) hF (IsAlgebraicSpace.yoneda_obj _)
        (IsAlgebraicSpace.yoneda_obj _)
    exact ⟨π'.U, c, _, hc, (holdsViaEvery_iff_forall _).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inl rfl) hsp _).mp (h i)) π'⟩
  choose V c d hsq hd using key
  have hc (i) : Etale (c i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (hsq i).flip (het i)
  have hcu : ⋃ i, Set.range (c i).base = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, y, hy⟩ := hcov (r x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := w i) x y hy.symm
    refine Set.mem_iUnion.mpr ⟨i, (hsq i).isoPullback.inv z, ?_⟩
    rw [← hz, ← (hsq i).isoPullback_inv_fst]
    rfl
  obtain ⟨h1, h2⟩ := Stacks.AlgebraicGeometry.sigmaDesc_smooth_surjective c
    (fun i => inferInstance) hcu
  refine ⟨π, (?_ : Smooth r)⟩
  have h3 : Smooth (Sigma.desc c ≫ r) := by
    have hi (i) : Smooth (c i ≫ r) := by
      rw [(hsq i).w]
      have := hd i
      have := het i
      infer_instance
    have : Sigma.desc c ≫ r = Sigma.desc fun i => c i ≫ r := by
      ext i : 1
      simp
    rw [this]
    have hloc : IsZariskiLocalAtSource @Smooth :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    exact IsZariskiLocalAtSource.sigmaDesc hi
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth (Sigma.desc c) r

end HodgeAtoms.Stack

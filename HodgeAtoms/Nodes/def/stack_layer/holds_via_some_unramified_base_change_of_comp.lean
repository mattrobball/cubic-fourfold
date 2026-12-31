module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public section

open CategoryTheory Limits AlgebraicGeometry MorphismProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Let `m : S ⟶ U` be a map to an algebraic space, `u : U ⟶ T` a map to a scheme and
`s : T' ⟶ U` a point. If `m ≫ u` is unramified on an étale presentation of `S`, then the base
change `S ×_U T' ⟶ T'` of `m` along `s` is unramified on an étale presentation. No condition on
`u` is needed. -/
@[blueprint "holds_via_some_unramified_base_change_of_comp"]
theorem holdsViaSome_unramified_baseChange_of_comp
    {R S U : SchemePresheaf.{u}} {T T' : Scheme.{u}} (hU : IsAlgebraicSpace U)
    (m : S ⟶ U) (s : yoneda.obj T' ⟶ U) (uS : U ⟶ yoneda.obj T)
    (i : R ⟶ S) (r : R ⟶ yoneda.obj T')
    (hpb : IsPullback i r m s)
    (h : HoldsViaSome @Unramified (m ≫ uS)) :
    HoldsViaSome @Unramified r := by
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    relative_isStableUnderComposition _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    relative_isStableUnderComposition _
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Unramified) (q := m ≫ uS)).mp h
  obtain ⟨V, a, ha⟩ := hU.exists_etaleAtlas
  have hr : yoneda.relativelyRepresentable a := ha.etale.rep
  -- The chart `E ×_U V` of the source and the chart `T' ×_U V` of the test scheme.
  have sq₁ := hr.isPullback (π.a ≫ m)
  have sq₂ := hr.isPullback s
  set p₁ := hr.snd (π.a ≫ m)
  set p₂ := hr.snd s
  set f₁ : hr.pullback (π.a ≫ m) ⟶ V := yoneda.preimage (hr.fst (π.a ≫ m))
  set f₂ : hr.pullback s ⟶ V := yoneda.preimage (hr.fst s)
  have hf₁ : yoneda.map f₁ = hr.fst (π.a ≫ m) := yoneda.map_preimage _
  have hf₂ : yoneda.map f₂ = hr.fst s := yoneda.map_preimage _
  rw [← hf₁] at sq₁
  rw [← hf₂] at sq₂
  have sqW := (IsPullback.of_hasPullback f₁ f₂).map yoneda
  have sqT := sqW.paste_vert sq₂
  rw [sq₁.w] at sqT
  have hw : (yoneda.map (pullback.fst f₁ f₂ ≫ p₁) ≫ π.a) ≫ m =
      yoneda.map (pullback.snd f₁ f₂ ≫ p₂) ≫ s := by
    have := sqT.w
    simpa only [Functor.map_comp, Category.assoc] using this
  set c : yoneda.obj (pullback f₁ f₂) ⟶ R :=
    hpb.lift (yoneda.map (pullback.fst f₁ f₂ ≫ p₁) ≫ π.a)
      (yoneda.map (pullback.snd f₁ f₂ ≫ p₂)) hw with hc
  have hci : c ≫ i = yoneda.map (pullback.fst f₁ f₂) ≫ yoneda.map p₁ ≫ π.a := by
    rw [hc, hpb.lift_fst, Functor.map_comp, Category.assoc]
  have hcr : c ≫ r = yoneda.map (pullback.snd f₁ f₂ ≫ p₂) := by
    rw [hc, hpb.lift_snd]
  -- `c` is the base change along `i` of the composite chart of `S`.
  have sqc : IsPullback c (yoneda.map (pullback.fst f₁ f₂)) i (yoneda.map p₁ ≫ π.a) := by
    refine IsPullback.of_right (h₁₂ := r) (v₁₃ := s) (h₂₂ := m) ?_ hci hpb.flip
    rw [hcr, Functor.map_comp]
    exact sqT.flip
  have hp₁e : MorphismProperty.presheaf @Etale.{u} (yoneda.map p₁) :=
    (MorphismProperty.presheaf @Etale.{u}).of_isPullback sq₁ ha.etale
  have hp₁s : MorphismProperty.presheaf @Surjective.{u} (yoneda.map p₁) :=
    (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq₁ ha.surjective
  have hce : MorphismProperty.presheaf @Etale.{u} c :=
    (MorphismProperty.presheaf @Etale.{u}).of_isPullback sqc.flip
      ((MorphismProperty.presheaf @Etale.{u}).comp_mem _ _ hp₁e π.isEtaleAtlas.etale)
  have hcs : MorphismProperty.presheaf @Surjective.{u} c :=
    (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sqc.flip
      ((MorphismProperty.presheaf @Surjective.{u}).comp_mem _ _ hp₁s π.isEtaleAtlas.surjective)
  -- Unramifiedness of the chart over `T'`.
  have het₁ : Etale p₁ := ha.etale.property _ _ _ sq₁
  have het₂ : Etale p₂ := ha.etale.property _ _ _ sq₂
  set v : V ⟶ T := yoneda.preimage (a ≫ uS) with hv
  have hfv : f₁ ≫ v = p₁ ≫ yoneda.preimage (π.a ≫ m ≫ uS) := by
    apply yoneda.map_injective
    have h1 := congrArg (· ≫ uS) sq₁.w
    simpa only [Functor.map_comp, hv, yoneda.map_preimage, Category.assoc] using h1
  have : Unramified (yoneda.preimage (π.a ≫ m ≫ uS)) := hπ
  have : Unramified (f₁ ≫ v) := by rw [hfv]; infer_instance
  have : Unramified f₁ := Unramified.of_comp f₁ v
  refine (holdsViaSome_iff_exists (P := @Unramified) (q := r)).mpr
    ⟨⟨pullback f₁ f₂, c, hce, hcs⟩, ?_⟩
  show Unramified (yoneda.preimage (c ≫ r))
  rw [hcr, Functor.preimage_map]
  infer_instance

end HodgeAtoms.Stack

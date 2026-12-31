module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- Composing étale atlases of the pullbacks along a flat, locally of finite presentation,
jointly surjective covering family with the projections to `X` gives a jointly surjective
family of flat, locally of finite presentation charts from schemes. Step of
`isAlgebraicSpace_of_fppf_pullbacks` (Stacks, Tag 04SK). -/
@[blueprint "marked_curve_family_fppf_recognition.alg_space_fppf_descent_charts"]
theorem exists_flatCharts_of_fppfCover_algebraicSpacePullbacks {T : Scheme.{u}} {ι : Type v}
    {V : ι → Scheme.{u}} (φ : ∀ i, V i ⟶ T)
    (hflat : ∀ i, Flat (φ i)) (hlfp : ∀ i, LocallyOfFinitePresentation (φ i))
    (hsurj : ∀ t : T, ∃ i, t ∈ Set.range (φ i))
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
    (h : ∀ i, IsAlgebraicSpace (pullback π (yoneda.map (φ i)))) :
    ∃ (W : ι → Scheme.{u}) (b : ∀ i, yoneda.obj (W i) ⟶ X),
      ∃ (hbF : ∀ i, MorphismProperty.presheaf @Flat (b i)),
      ∃ (_hbL : ∀ i, MorphismProperty.presheaf @LocallyOfFinitePresentation (b i)),
        ∀ ⦃S : Scheme.{u}⦄ (g : yoneda.obj S ⟶ X) (s : S),
          ∃ i, s ∈ Set.range ((hbF i).rep.snd g) := by
  classical
  have hatlas : ∀ i, ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ pullback π (yoneda.map (φ i))),
      EtaleAtlas a := fun i => (h i).exists_etaleAtlas
  choose W a ha using hatlas
  have hbF : ∀ i, MorphismProperty.presheaf @Flat
      (a i ≫ pullback.fst π (yoneda.map (φ i))) := by
    intro i
    have hcomp : (MorphismProperty.presheaf @Flat.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Flat.{u})
    have : MorphismProperty.RespectsIso @Flat.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have haF : MorphismProperty.presheaf @Flat (a i) :=
      MorphismProperty.relative_of_snd (ha i).relativelyRepresentable
        (fun _T g => by have := (ha i).etale_snd g; infer_instance)
    have hbc : (MorphismProperty.presheaf @Flat.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Flat.{u})
    have hsndF : MorphismProperty.presheaf @Flat (pullback.fst π (yoneda.map (φ i))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π (yoneda.map (φ i))).flip
        (MorphismProperty.relative_map (hflat i))
    exact MorphismProperty.comp_mem _ _ _ haF hsndF
  have hbL : ∀ i, MorphismProperty.presheaf @LocallyOfFinitePresentation
      (a i ≫ pullback.fst π (yoneda.map (φ i))) := by
    intro i
    have hcomp : (MorphismProperty.presheaf @LocallyOfFinitePresentation.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition
        (F := yoneda) (P := @LocallyOfFinitePresentation.{u})
    have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have haL : MorphismProperty.presheaf @LocallyOfFinitePresentation (a i) :=
      MorphismProperty.relative_of_snd (ha i).relativelyRepresentable
        (fun _T g => by have := (ha i).etale_snd g; infer_instance)
    have hbc : (MorphismProperty.presheaf @LocallyOfFinitePresentation.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange
        (F := yoneda) (P := @LocallyOfFinitePresentation.{u})
    have hsndL : MorphismProperty.presheaf @LocallyOfFinitePresentation
        (pullback.fst π (yoneda.map (φ i))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π (yoneda.map (φ i))).flip
        (MorphismProperty.relative_map (hlfp i))
    exact MorphismProperty.comp_mem _ _ _ haL hsndL
  refine ⟨W, fun i => a i ≫ pullback.fst π (yoneda.map (φ i)), hbF, hbL, ?_⟩
  intro S g s
  obtain ⟨σ, hσ⟩ : ∃ σ : S ⟶ T, yoneda.map σ = g ≫ π :=
    ⟨yoneda.preimage (g ≫ π), yoneda.map_preimage _⟩
  obtain ⟨i, y, hy⟩ := hsurj (σ s)
  obtain ⟨ŝ, hŝ1, hŝ2⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback σ (φ i)) s y hy.symm
  set gV : yoneda.obj (pullback σ (φ i)) ⟶ pullback π (yoneda.map (φ i)) :=
    pullback.lift (yoneda.map (pullback.fst σ (φ i)) ≫ g)
      (yoneda.map (pullback.snd σ (φ i))) (by
        rw [Category.assoc, ← hσ, ← Functor.map_comp, ← Functor.map_comp,
          Limits.pullback.condition]) with hgVdef
  have hgV_fst : gV ≫ pullback.fst π (yoneda.map (φ i)) =
      yoneda.map (pullback.fst σ (φ i)) ≫ g := pullback.lift_fst _ _ _
  have hgV_snd : gV ≫ pullback.snd π (yoneda.map (φ i)) =
      yoneda.map (pullback.snd σ (φ i)) := pullback.lift_snd _ _ _
  set F := (ha i).relativelyRepresentable.pullback gV with hFdef
  set α : F ⟶ W i := (ha i).relativelyRepresentable.fst' gV with hαdef
  set β : F ⟶ pullback σ (φ i) := (ha i).relativelyRepresentable.snd gV with hβdef
  have hβα : yoneda.map α ≫ a i = yoneda.map β ≫ gV := by
    have hw := (ha i).relativelyRepresentable.w gV
    rw [← Functor.relativelyRepresentable.map_fst'] at hw
    exact hw
  obtain ⟨w, hw⟩ : ∃ w : F, β w = ŝ := ((ha i).surjective_snd gV).surj ŝ
  have hliftproof : yoneda.map α ≫ (a i ≫ pullback.fst π (yoneda.map (φ i))) =
      yoneda.map (β ≫ pullback.fst σ (φ i)) ≫ g := by
    rw [← Category.assoc, hβα, Category.assoc, hgV_fst,
      ← Category.assoc (yoneda.map β) (yoneda.map (pullback.fst σ (φ i))) g,
      ← Functor.map_comp]
  set hliftE : F ⟶ (hbF i).rep.pullback g :=
    (hbF i).rep.lift (yoneda.map α) (β ≫ pullback.fst σ (φ i)) hliftproof with hliftEdef
  have hliftE_snd : hliftE ≫ (hbF i).rep.snd g = β ≫ pullback.fst σ (φ i) :=
    (hbF i).rep.lift_snd _ _ _
  refine ⟨i, hliftE w, ?_⟩
  rw [← Scheme.Hom.comp_apply, hliftE_snd, Scheme.Hom.comp_apply, hw, hŝ1]

end HodgeAtoms.Stack

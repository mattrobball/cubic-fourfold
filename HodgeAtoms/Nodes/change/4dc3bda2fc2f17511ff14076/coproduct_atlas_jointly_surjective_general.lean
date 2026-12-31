module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import StacksFrontier.CategoryTheory.PullbackCancelMono

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- The étale presentations of the summands of a coproduct of algebraic spaces, for a family
indexed by a `u`-small type in any universe, composed with the coproduct inclusions, are
jointly surjective after base change to any scheme: every point of the scheme lies in the
range of the representing pullback for some summand. -/
@[blueprint "coproduct_atlas_jointly_surjective_general"]
theorem coproductAtlas_jointlySurjective_general {I : Type v} [Small.{u} I] {T : Scheme.{u}}
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (π : ∀ i, EtalePresentation (Z i).obj)
    (ha : ∀ i, MorphismProperty.presheaf @Etale ((π i).a ≫ (ι i).hom))
    (g : yoneda.obj T ⟶ W.obj) (t : T) :
    ∃ i, t ∈ Set.range ((ha i).rep.snd g) := by
  -- The subsheaf of sections that locally come from a summand.
  let D : Subfunctor W.obj := ⨆ i, Subfunctor.range (ι i).hom
  let A := D.sheafify Scheme.fppfTopology
  have hA : Presheaf.IsSheaf Scheme.fppfTopology A.toFunctor :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (D.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1 W.property.isSheaf))
  have hle (i : I) : Subfunctor.range (ι i).hom ≤ A :=
    le_trans (le_iSup (fun i => Subfunctor.range (ι i).hom) i) (D.le_sheafify _)
  let k (i : I) : (Z i).obj ⟶ A.toFunctor := Subfunctor.lift (ι i).hom (hle i)
  have hk (i : I) : k i ≫ A.ι = (ι i).hom := by simp [k]
  -- Lift a point first to a member of the covering sieve, then to its presentation.
  have hlift (S : Scheme.{u}) (f : yoneda.obj S ⟶ W.obj)
      (hf : yonedaEquiv f ∈ A.obj (op S)) (s : S) :
      ∃ (i : I) (R : Scheme.{u}) (q : R ⟶ S) (r : R)
        (b : yoneda.obj R ⟶ yoneda.obj (π i).U),
        q r = s ∧ b ≫ (π i).a ≫ (ι i).hom = yoneda.map q ≫ f := by
    have hcov : D.sieveOfSection (yonedaEquiv f) ∈ Scheme.fppfTopology S := hf
    -- Only joint surjectivity of the fppf cover is needed here.
    have htop : Scheme.fppfTopology.{u} ≤ Scheme.grothendieckTopology ⊤ :=
      Scheme.grothendieckTopology_monotone (P := @Flat ⊓ @LocallyOfFinitePresentation) le_top
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
      (P := ⊤) (htop S hcov)
    obtain ⟨j, y, hy⟩ := 𝒰.exists_eq s
    have hmem : W.obj.map (𝒰.f j).op (yonedaEquiv f) ∈ D.obj (op (𝒰.X j)) :=
      @h𝒰 _ (𝒰.f j) (.mk j)
    simp only [D, Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
      Set.mem_range] at hmem
    obtain ⟨i, x, hx⟩ := hmem
    let p : yoneda.obj (𝒰.X j) ⟶ (Z i).obj := yonedaEquiv.symm x
    have hp : p ≫ (ι i).hom = yoneda.map (𝒰.f j) ≫ f := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, ← yonedaEquiv_naturality]
      simpa only [p, Equiv.apply_symm_apply] using hx
    let hrep := (π i).isEtaleAtlas.relativelyRepresentable
    obtain ⟨r, hr⟩ := ((π i).isEtaleAtlas.surjective_snd p).surj y
    refine ⟨i, _, hrep.snd p ≫ 𝒰.f j, r, hrep.fst p, ?_, ?_⟩
    · rw [Scheme.Hom.comp_apply]
      exact (congrArg (𝒰.f j) hr).trans hy
    · rw [← Category.assoc, hrep.w, Category.assoc, hp, yoneda.map_comp, Category.assoc]
  -- Pullbacks of maps to the subsheaf can be computed over W.
  have hΔ : RepresentableDiagonal A.toFunctor := by
    apply representableDiagonal_iff.2
    intro Y b S f
    obtain ⟨R, q, c, h⟩ :=
      W.property.representableDiagonal.relativelyRepresentable (b ≫ A.ι) (f ≫ A.ι)
    exact ⟨R, q, c, Stacks.CategoryTheory.isPullback_of_comp_mono A.ι h⟩
  let a (i : I) := (π i).a ≫ k i
  have he (i : I) : MorphismProperty.presheaf @Etale (a i) := by
    refine ⟨hΔ.relativelyRepresentable (a i), ?_⟩
    intro S R f b q sq
    have h := Stacks.CategoryTheory.isPullback_comp_mono sq A.ι
    have hcomp : a i ≫ A.ι = (π i).a ≫ (ι i).hom := by
      simp only [a, Category.assoc, hk]
    rw [hcomp] at h
    exact (ha i).property _ _ _ h
  have hs (S : Scheme.{u}) (f : yoneda.obj S ⟶ A.toFunctor) (s : S) :
      ∃ i, s ∈ Set.range ((he i).rep.snd f) := by
    obtain ⟨i, R, q, r, b, hr, hb⟩ := hlift S (f ≫ A.ι) (yonedaEquiv f).property s
    have hw : b ≫ a i = yoneda.map q ≫ f := by
      apply (cancel_mono A.ι).1
      simpa only [a, Category.assoc, hk] using hb
    refine ⟨i, (he i).rep.lift b q hw r, ?_⟩
    rw [← Scheme.Hom.comp_apply, Functor.relativelyRepresentable.lift_snd, hr]
  have hspace : IsAlgebraicSpace A.toFunctor := by
    obtain ⟨J, ⟨e⟩⟩ := Small.equiv_small (α := I)
    refine isAlgebraicSpace_of_etale_cover hA hΔ (fun j : J => a (e.symm j))
      (fun j => he (e.symm j)) ?_
    intro S f s
    obtain ⟨i, hi⟩ := hs S f s
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact ⟨j, hi⟩
  -- The inclusions all factor through this algebraic space. Their coproduct does too.
  let V : AlgSpace.{u} := ⟨A.toFunctor, hspace⟩
  let j : V ⟶ W := ObjectProperty.homMk A.ι
  let c := Cofan.mk V (fun i => ObjectProperty.homMk (k i) : ∀ i, Z i ⟶ V)
  let l : W ⟶ V := hι.desc c
  have hl : l ≫ j = 𝟙 W := by
    apply hι.hom_ext
    intro i
    rw [← Category.assoc, hι.fac c]
    have hi : c.ι.app i ≫ j = ι i.as := by
      apply ObjectProperty.hom_ext
      exact hk i.as
    exact hi.trans (Category.comp_id (ι i.as)).symm
  have hg : yonedaEquiv g ∈ A.obj (op T) := by
    have h : l.hom ≫ A.ι = 𝟙 W.obj := congrArg InducedCategory.Hom.hom hl
    have hm : yonedaEquiv ((g ≫ l.hom) ≫ A.ι) ∈ A.obj (op T) :=
      (yonedaEquiv (g ≫ l.hom)).property
    rwa [Category.assoc, h, Category.comp_id] at hm
  obtain ⟨i, R, q, r, b, hr, hb⟩ := hlift T g hg t
  refine ⟨i, (ha i).rep.lift b q hb r, ?_⟩
  rw [← Scheme.Hom.comp_apply, Functor.relativelyRepresentable.lift_snd, hr]

end HodgeAtoms.Stack

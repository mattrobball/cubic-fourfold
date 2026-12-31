module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import StacksFrontier.AlgebraicGeometry.Spaces.Representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stacks_04S6_bridge

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Bootstrap (Stacks, Theorem 80.10.1, Tag 04S6, condition (6)) in family form: an fppf
sheaf with representable diagonal receiving a jointly surjective family of representably
flat, locally of finite presentation charts from schemes admits an étale atlas. Step of
`isAlgebraicSpace_of_fppf_pullbacks` (Stacks, Tag 04SK). -/
@[blueprint "marked_curve_family_fppf_recognition.alg_space_fppf_descent_flat_atlas"]
theorem exists_etaleAtlas_of_flatCharts_representableDiagonal {X : SchemePresheaf.{u}}
    (_hX : Presheaf.IsSheaf Scheme.fppfTopology X) (_hΔ : RepresentableDiagonal X)
    {ι : Type u} {W : ι → Scheme.{u}} (b : ∀ i, yoneda.obj (W i) ⟶ X)
    (hbF : ∀ i, MorphismProperty.presheaf @Flat (b i))
    (_hbL : ∀ i, MorphismProperty.presheaf @LocallyOfFinitePresentation (b i))
    (_hs : ∀ ⦃S : Scheme.{u}⦄ (g : yoneda.obj S ⟶ X) (s : S),
      ∃ i, s ∈ Set.range ((hbF i).rep.snd g)) :
    ∃ (V : Scheme.{u}) (a : yoneda.obj V ⟶ X), EtaleAtlas a := by
  classical
  -- Glue the family to a single chart `q` out of the coproduct scheme `∐ W i`
  -- (an fppf sheaf is a Zariski sheaf).
  have hZ : Presieve.IsSheaf Scheme.zariskiTopology X :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((isSheaf_iff_isSheaf_of_type _ _).1 _hX)
  obtain ⟨q, hq⟩ := exists_yoneda_sigma_desc hZ b
  have hqrep : yoneda.relativelyRepresentable q := _hΔ.relativelyRepresentable q
  -- The glued chart is representably flat and locally of finite presentation:
  -- the representing scheme map is Zariski-locally on the source a base change of a summand.
  have hqF : MorphismProperty.presheaf @Flat q := by
    have : MorphismProperty.RespectsIso @Flat.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    refine MorphismProperty.relative_of_snd hqrep (fun T g => ?_)
    have : IsZariskiLocalAtSource @Flat.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    let 𝒱 := (sigmaOpenCover W).pullback₁ (hqrep.fst' g)
    refine IsZariskiLocalAtSource.of_openCover 𝒱 fun (i : ι) => ?_
    have sq := ((IsPullback.of_hasPullback (hqrep.fst' g) (Sigma.ι W i)).flip.map yoneda).paste_vert
      (hqrep.isPullback' g)
    rw [← Functor.map_comp, hq] at sq
    exact (hbF i).property g _ _ sq
  have hqL : MorphismProperty.presheaf @LocallyOfFinitePresentation q := by
    have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    refine MorphismProperty.relative_of_snd hqrep (fun T g => ?_)
    have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    let 𝒱 := (sigmaOpenCover W).pullback₁ (hqrep.fst' g)
    refine IsZariskiLocalAtSource.of_openCover 𝒱 fun (i : ι) => ?_
    have sq := ((IsPullback.of_hasPullback (hqrep.fst' g) (Sigma.ι W i)).flip.map yoneda).paste_vert
      (hqrep.isPullback' g)
    rw [← Functor.map_comp, hq] at sq
    exact (_hbL i).property g _ _ sq
  -- The glued chart is jointly surjective after every base change to a scheme.
  have hqSurj : ∀ ⦃S : Scheme.{u}⦄ (g : yoneda.obj S ⟶ X) (s : S),
      ∃ w, hqF.rep.snd g w = s := by
    intro S g s
    obtain ⟨i, w, hw⟩ := _hs g s
    let k := hqF.rep.lift (yoneda.map ((hbF i).rep.fst' g ≫ Sigma.ι W i)) ((hbF i).rep.snd g)
      (by simpa [hq, Functor.relativelyRepresentable.map_fst'] using (hbF i).rep.w g)
    exact ⟨k w, by rw [← Scheme.Hom.comp_apply, hqF.rep.lift_snd]; exact hw⟩
  -- Apply the Stacks 04S6 bootstrap on all schemes: base changes of `q` are
  -- represented by the flat, locally of finite presentation, surjective maps
  -- `hqF.rep.snd g`, whose identity charts exhibit them as algebraic spaces.
  have hpre : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ X),
      yoneda.preimage (𝟙 (yoneda.obj (hqF.rep.pullback g)) ≫
        yoneda.map (hqF.rep.snd g)) = hqF.rep.snd g := by
    intro T g
    apply yoneda.map_injective
    rw [yoneda.map_preimage, Category.id_comp]
  have hRep : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ X),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj (∐ W)) (p₂ : A ⟶ yoneda.obj T),
        IsPullback p₁ p₂ q g ∧
        Presieve.IsSheaf Scheme.fppfTopology A ∧
        (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
          MorphismProperty.presheaf @Etale.{u} aE ∧
          MorphismProperty.presheaf @Surjective.{u} aE ∧
          Flat (yoneda.preimage (aE ≫ p₂)) ∧
          LocallyOfFinitePresentation (yoneda.preimage (aE ≫ p₂)) ∧
          Surjective (yoneda.preimage (aE ≫ p₂))) := by
    intro T g
    have : MorphismProperty.ContainsIdentities (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      ⟨fun X => inferInstance⟩
    have : MorphismProperty.ContainsIdentities (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
      ⟨fun X => inferInstance⟩
    have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.RespectsIso (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    refine ⟨yoneda.obj (hqF.rep.pullback g), yoneda.map (hqF.rep.fst' g),
      yoneda.map (hqF.rep.snd g), hqF.rep.isPullback' g, ?_, hqF.rep.pullback g, 𝟙 _, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    · exact Stacks.CategoryTheory.MorphismProperty.presheaf_id _ _
    · exact Stacks.CategoryTheory.MorphismProperty.presheaf_id _ _
    · rw [hpre g]; exact hqF.property_snd g
    · rw [hpre g]; exact hqL.property_snd g
    · rw [hpre g]
      constructor
      intro t
      exact hqSurj g t
  obtain ⟨-, U, a, haEt, haSurj⟩ :=
    Stacks04S6Bridge.isAlgebraicSpace_of_flat_surjective_spaceRep_chart X
      ((isSheaf_iff_isSheaf_of_type _ _).1 _hX) (∐ W) q hRep
  exact ⟨U, a, ⟨haEt, haSurj⟩⟩

end HodgeAtoms.Stack

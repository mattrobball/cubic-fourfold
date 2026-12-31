module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A morphism `q : Z ⟶ h_T` from a presheaf of schemes to a representable presheaf satisfies
`MorphismProperty.presheaf @IsFinite` if and only if `Z` is isomorphic to a representable presheaf
`h_U` whose induced morphism `U ⟶ T` is finite. -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff"]
theorem finite_presheaf_iff {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : Z ⟶ yoneda.obj T) :
    MorphismProperty.presheaf @IsFinite q ↔
      ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)) := by
  constructor
  · intro hq
    let U := hq.rep.pullback (𝟙 (yoneda.obj T))
    have pb : IsPullback (hq.rep.fst (𝟙 (yoneda.obj T)))
        (yoneda.map (hq.rep.snd (𝟙 (yoneda.obj T)))) q (𝟙 (yoneda.obj T)) :=
      hq.rep.isPullback (𝟙 (yoneda.obj T))
    let e : yoneda.obj U ≅ Z :=
      pb.isoIsPullback Z (yoneda.obj T) (IsPullback.id_horiz q)
    have he : e.hom ≫ q = yoneda.map (hq.rep.snd (𝟙 (yoneda.obj T))) :=
      pb.isoIsPullback_hom_snd Z (yoneda.obj T) (IsPullback.id_horiz q)
    refine ⟨U, e, ?_⟩
    rw [he, yoneda.preimage_map]
    exact hq.property_snd (𝟙 (yoneda.obj T))
  · rintro ⟨U, e, hf⟩
    have : IsFinite (yoneda.preimage (e.hom ≫ q)) := hf
    have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    refine MorphismProperty.relative.of_exists fun A g => ?_
    let f : U ⟶ T := yoneda.preimage (e.hom ≫ q)
    let g' : A ⟶ T := yoneda.preimage g
    have : IsFinite f := hf
    have hf_map : yoneda.map f = e.hom ≫ q := yoneda.map_preimage (e.hom ≫ q)
    have hg_map : yoneda.map g' = g := yoneda.map_preimage g
    have hpb_sch : IsPullback (pullback.fst f g') (pullback.snd f g') f g' :=
      IsPullback.of_hasPullback f g'
    have hpb_yon : IsPullback (yoneda.map (pullback.fst f g')) (yoneda.map (pullback.snd f g'))
        (yoneda.map f) (yoneda.map g') := hpb_sch.map yoneda
    have hpb_q : IsPullback (yoneda.map (pullback.fst f g') ≫ e.hom)
        (yoneda.map (pullback.snd f g')) q g := by
      refine IsPullback.of_iso hpb_yon (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp [hf_map]
      · simp [hg_map]
    exact ⟨pullback f g', yoneda.map (pullback.fst f g') ≫ e.hom, pullback.snd f g', hpb_q,
      inferInstance⟩

end HodgeAtoms.Stack.IntegralSubstack

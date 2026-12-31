module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A finite scheme representative of the pullback of `q : F ⟶ h_E` along `v : V ⟶ E` gives one
of the pullback along `g ≫ v` for any morphism `g : W ⟶ V`, namely its base change along `g`. -/
@[blueprint "finite_inertia_of_separated.affine_etale_cover_from_local_finite_scheme.base_change"]
theorem finite_representative_base_change
    {E : Scheme.{u}} {F : SchemePresheaf.{u}} (q : F ⟶ yoneda.obj E)
    {V : Scheme.{u}} (v : V ⟶ E) {Z : Scheme.{u}} (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q (yoneda.map v)) (hf : IsFinite f)
    (hcompat : iso.hom ≫ pullback.snd q (yoneda.map v) = yoneda.map f)
    {W : Scheme.{u}} (g : W ⟶ V) :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ W) (iso' : yoneda.obj Z' ≅ pullback q (yoneda.map (g ≫ v))),
      IsFinite f' ∧ iso'.hom ≫ pullback.snd q (yoneda.map (g ≫ v)) = yoneda.map f' := by
  have h1 : IsPullback (yoneda.map (pullback.fst f g)) (yoneda.map (pullback.snd f g))
      (yoneda.map f) (yoneda.map g) :=
    (IsPullback.of_hasPullback f g).map yoneda
  have h2 : IsPullback iso.hom (yoneda.map f) (pullback.snd q (yoneda.map v)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [hcompat]⟩
  have h3 : IsPullback (pullback.fst q (yoneda.map v)) (pullback.snd q (yoneda.map v)) q
      (yoneda.map v) := IsPullback.of_hasPullback _ _
  have h := (h1.paste_horiz h2).paste_horiz h3
  have hb : (yoneda.map g ≫ 𝟙 _) ≫ yoneda.map v = yoneda.map (g ≫ v) := by simp
  rw [hb] at h
  exact ⟨pullback f g, pullback.snd f g, h.isoPullback, inferInstance, h.isoPullback_hom_snd⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated

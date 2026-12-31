module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two charts of a presheaf over the same target, pulled back along the same morphism
of schemes, are canonically isomorphic compatibly with their sections. -/
theorem expansion_chart_compare_iso
    {Z Z' T S : Scheme.{u}} {q : Z ⟶ T} {q' : Z' ⟶ T} {b : T ⟶ S}
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} {p : yoneda.obj Z ⟶ W} {p' : yoneda.obj Z' ⟶ W}
    {w : W ⟶ yoneda.obj S}
    (hp : IsPullback p (yoneda.map q) w (yoneda.map b))
    (hp' : IsPullback p' (yoneda.map q') w (yoneda.map b)) :
    ∃ e : Z ≅ Z', e.hom ≫ q' = q ∧ yoneda.map e.hom ≫ p' = p ∧
      ∀ (d : T ⟶ Z) (d' : T ⟶ Z'), d ≫ q = 𝟙 T → d' ≫ q' = 𝟙 T →
        yoneda.map d ≫ p = yoneda.map d' ≫ p' → d ≫ e.hom = d' := by
  let iso : yoneda.obj Z ≅ yoneda.obj Z' :=
    IsPullback.isoIsPullback W (yoneda.obj T) hp hp'
  let e : Z ≅ Z' := yoneda.preimageIso iso
  have he : yoneda.map e.hom = iso.hom := yoneda.map_preimage iso.hom
  have hq : e.hom ≫ q' = q := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, he]
    exact IsPullback.isoIsPullback_hom_snd W (yoneda.obj T) hp hp'
  have hp_eq : yoneda.map e.hom ≫ p' = p := by
    rw [he]
    exact IsPullback.isoIsPullback_hom_fst W (yoneda.obj T) hp hp'
  refine ⟨e, hq, hp_eq, ?_⟩
  intro d d' hd hd' hsec
  apply yoneda.map_injective
  apply hp'.hom_ext
  · rw [yoneda.map_comp, Category.assoc, hp_eq, hsec]
  · have h1 : yoneda.map (d ≫ e.hom) ≫ yoneda.map q' = 𝟙 (yoneda.obj T) := by
      rw [← yoneda.map_comp, Category.assoc, hq, hd, yoneda.map_id]
    have h2 : yoneda.map d' ≫ yoneda.map q' = 𝟙 (yoneda.obj T) := by
      rw [← yoneda.map_comp, hd', yoneda.map_id]
    rw [h1, h2]

end HodgeAtoms.Stack

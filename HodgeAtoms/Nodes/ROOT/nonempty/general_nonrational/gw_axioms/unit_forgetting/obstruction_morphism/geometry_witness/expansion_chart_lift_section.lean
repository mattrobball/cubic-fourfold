module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given a pullback square of presheaves on schemes whose top-left vertex is represented
by `Z`, a section `d` of `w : W ⟶ yoneda.obj S` over the identity of `S` lifts uniquely
to a morphism `δ : U ⟶ Z` with `δ ≫ q = 𝟙 U` and `yoneda.map δ ≫ p = yoneda.map f ≫ d`. -/
theorem expansion_chart_lift_section
    {Z U S : Scheme.{u}} (q : Z ⟶ U) (f : U ⟶ S)
    (W : Scheme.{u}ᵒᵖ ⥤ Type u)
    (p : yoneda.obj Z ⟶ W) (w : W ⟶ yoneda.obj S)
    (hp : IsPullback p (yoneda.map q) w (yoneda.map f))
    (d : yoneda.obj S ⟶ W) (hd : d ≫ w = 𝟙 (yoneda.obj S)) :
    ∃! δ : U ⟶ Z, δ ≫ q = 𝟙 U ∧ yoneda.map δ ≫ p = yoneda.map f ≫ d := by
  have hcompat : (yoneda.map f ≫ d) ≫ w = (𝟙 (yoneda.obj U)) ≫ yoneda.map f := by
    rw [Category.assoc, hd, Category.comp_id, Category.id_comp]
  let L : yoneda.obj U ⟶ yoneda.obj Z :=
    hp.lift (yoneda.map f ≫ d) (𝟙 (yoneda.obj U)) hcompat
  let δ : U ⟶ Z := yoneda.preimage L
  have hL : yoneda.map δ = L := yoneda.map_preimage L
  have hLq : L ≫ yoneda.map q = 𝟙 (yoneda.obj U) :=
    hp.lift_snd (yoneda.map f ≫ d) (𝟙 (yoneda.obj U)) hcompat
  have hLp : L ≫ p = yoneda.map f ≫ d :=
    hp.lift_fst (yoneda.map f ≫ d) (𝟙 (yoneda.obj U)) hcompat
  have hq : δ ≫ q = 𝟙 U := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hL, hLq]
    simp
  have hpδ : yoneda.map δ ≫ p = yoneda.map f ≫ d := by
    rw [hL]
    exact hLp
  refine ⟨δ, ⟨hq, hpδ⟩, ?_⟩
  rintro δ' ⟨hδ'q, hδ'p⟩
  refine yoneda.map_injective (hp.hom_ext ?_ ?_)
  · rw [hδ'p, hpδ]
  · have h1 : yoneda.map δ' ≫ yoneda.map q = 𝟙 (yoneda.obj U) := by
      rw [← Functor.map_comp, hδ'q]
      simp
    have h2 : yoneda.map δ ≫ yoneda.map q = 𝟙 (yoneda.obj U) := by
      rw [← Functor.map_comp, hq]
      simp
    rw [h1, h2]

end HodgeAtoms.Stack

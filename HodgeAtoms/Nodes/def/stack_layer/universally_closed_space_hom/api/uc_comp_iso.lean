module

public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Universal closedness of a morphism to a representable presheaf is unchanged when the
morphism is precomposed with an isomorphism of presheaves. -/
theorem isUniversallyClosedHom_comp_iso {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (e : X ≅ Y) (q : Y ⟶ yoneda.obj T) :
    IsUniversallyClosedHom (e.hom ≫ q) ↔ IsUniversallyClosedHom q := by
  constructor
  · -- from universal closedness of `e.hom ≫ q` to that of `q`
    intro h T' s
    -- γ : pullback q m ⟶ pullback (e.hom ≫ q) m, with γ ≫ snd = snd q m
    have hcomm' : (pullback.fst q (yoneda.map s) ≫ e.inv) ≫ (e.hom ≫ q) =
        pullback.snd q (yoneda.map s) ≫ yoneda.map s := by
      rw [Category.assoc, ← Category.assoc e.inv e.hom q, Iso.inv_hom_id,
        Category.id_comp, pullback.condition]
    let γ : pullback q (yoneda.map s) ⟶ pullback (e.hom ≫ q) (yoneda.map s) :=
      pullback.lift (pullback.fst q (yoneda.map s) ≫ e.inv)
        (pullback.snd q (yoneda.map s)) hcomm'
    have hγfst : γ ≫ pullback.fst (e.hom ≫ q) (yoneda.map s) =
        pullback.fst q (yoneda.map s) ≫ e.inv := pullback.lift_fst _ _ _
    have hγsnd : γ ≫ pullback.snd (e.hom ≫ q) (yoneda.map s) =
        pullback.snd q (yoneda.map s) := pullback.lift_snd _ _ _
    -- β : pullback (e.hom ≫ q) m ⟶ pullback q m, the inverse of γ
    have hcomm : pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom ≫ q =
        pullback.snd (e.hom ≫ q) (yoneda.map s) ≫ yoneda.map s := pullback.condition
    let β : pullback (e.hom ≫ q) (yoneda.map s) ⟶ pullback q (yoneda.map s) :=
      pullback.lift (pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom)
        (pullback.snd (e.hom ≫ q) (yoneda.map s)) hcomm
    have hβfst : β ≫ pullback.fst q (yoneda.map s) =
        pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom := pullback.lift_fst _ _ _
    have hβsnd : β ≫ pullback.snd q (yoneda.map s) =
        pullback.snd (e.hom ≫ q) (yoneda.map s) := pullback.lift_snd _ _ _
    have hβγ : β ≫ γ = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hγfst, ← Category.assoc, hβfst, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hγsnd, hβsnd, Category.id_comp]
    have hγβ : γ ≫ β = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hβfst, ← Category.assoc, hγfst, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hβsnd, hγsnd, Category.id_comp]
    have hIsoγ : IsIso γ := ⟨β, hγβ, hβγ⟩
    have hmap : Points.map (pullback.snd q (yoneda.map s)) =
        Points.map (pullback.snd (e.hom ≫ q) (yoneda.map s)) ∘ Points.map γ := by
      funext x
      exact (by rw [← hγsnd] : Points.map (pullback.snd q (yoneda.map s)) x =
        Points.map (γ ≫ pullback.snd (e.hom ≫ q) (yoneda.map s)) x).trans
        (pointsMap_comp γ _ x)
    rw [hmap]
    exact (h T' s).comp (isClosedMap_points_of_iso γ)
  · -- from universal closedness of `q` to that of `e.hom ≫ q`
    intro h T' s
    have hcomm : pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom ≫ q =
        pullback.snd (e.hom ≫ q) (yoneda.map s) ≫ yoneda.map s := pullback.condition
    let β : pullback (e.hom ≫ q) (yoneda.map s) ⟶ pullback q (yoneda.map s) :=
      pullback.lift (pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom)
        (pullback.snd (e.hom ≫ q) (yoneda.map s)) hcomm
    have hβfst : β ≫ pullback.fst q (yoneda.map s) =
        pullback.fst (e.hom ≫ q) (yoneda.map s) ≫ e.hom := pullback.lift_fst _ _ _
    have hβsnd : β ≫ pullback.snd q (yoneda.map s) =
        pullback.snd (e.hom ≫ q) (yoneda.map s) := pullback.lift_snd _ _ _
    have hcomm' : (pullback.fst q (yoneda.map s) ≫ e.inv) ≫ (e.hom ≫ q) =
        pullback.snd q (yoneda.map s) ≫ yoneda.map s := by
      rw [Category.assoc, ← Category.assoc e.inv e.hom q, Iso.inv_hom_id,
        Category.id_comp, pullback.condition]
    let γ : pullback q (yoneda.map s) ⟶ pullback (e.hom ≫ q) (yoneda.map s) :=
      pullback.lift (pullback.fst q (yoneda.map s) ≫ e.inv)
        (pullback.snd q (yoneda.map s)) hcomm'
    have hγfst : γ ≫ pullback.fst (e.hom ≫ q) (yoneda.map s) =
        pullback.fst q (yoneda.map s) ≫ e.inv := pullback.lift_fst _ _ _
    have hγsnd : γ ≫ pullback.snd (e.hom ≫ q) (yoneda.map s) =
        pullback.snd q (yoneda.map s) := pullback.lift_snd _ _ _
    have hβγ : β ≫ γ = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hγfst, ← Category.assoc, hβfst, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hγsnd, hβsnd, Category.id_comp]
    have hγβ : γ ≫ β = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hβfst, ← Category.assoc, hγfst, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hβsnd, hγsnd, Category.id_comp]
    have hIsoβ : IsIso β := ⟨γ, hβγ, hγβ⟩
    have hmap : Points.map (pullback.snd (e.hom ≫ q) (yoneda.map s)) =
        Points.map (pullback.snd q (yoneda.map s)) ∘ Points.map β := by
      funext x
      exact (by rw [← hβsnd] : Points.map (pullback.snd (e.hom ≫ q) (yoneda.map s)) x =
        Points.map (β ≫ pullback.snd q (yoneda.map s)) x).trans (pointsMap_comp β _ x)
    rw [hmap]
    exact (h T' s).comp (isClosedMap_points_of_iso β)

end HodgeAtoms.Stack

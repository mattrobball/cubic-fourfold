module

public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The map on points induced by an isomorphism of presheaves is a closed map. -/
theorem isClosedMap_points_of_iso {F G : SchemePresheaf.{u}} (α : F ⟶ G) [IsIso α] :
    IsClosedMap (Points.map α) := by
  have hα : ∀ x, Points.map (inv α) (Points.map α x) = x :=
    fun x => by rw [← pointsMap_comp, IsIso.hom_inv_id, pointsMap_id]
  have hα' : ∀ x, Points.map α (Points.map (inv α) x) = x :=
    fun x => by rw [← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id]
  intro S hS
  have hset : Points.map α '' S = Points.map (inv α) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.mem_preimage.2 (by rw [hα]; exact hy)
    · intro hx
      exact (Set.mem_image _ _ _).2 ⟨Points.map (inv α) x, Set.mem_preimage.1 hx, hα' x⟩
  rw [hset]
  exact hS.preimage (pointsMap_continuous (inv α))

/-- A universally closed morphism `q : W ⟶ h_U` from a presheaf to a representable presheaf is
in particular a closed map on points: it is the second projection of its base change along the
identity of `h_U`. -/
theorem isClosedMap_of_isUniversallyClosedHom {W : SchemePresheaf.{u}} {U : Scheme.{u}}
    (q : W ⟶ yoneda.obj U) (hq : IsUniversallyClosedHom q) :
    IsClosedMap (Points.map q) := by
  have hm : yoneda.map (𝟙 U) = 𝟙 (yoneda.obj U) := by simp
  have hc : 𝟙 W ≫ q = q ≫ yoneda.map (𝟙 U) := by
    rw [Category.id_comp, hm, Category.comp_id]
  let e : W ⟶ pullback q (yoneda.map (𝟙 U)) := pullback.lift (𝟙 W) q hc
  have he1 : e ≫ pullback.fst q (yoneda.map (𝟙 U)) = 𝟙 W := pullback.lift_fst _ _ _
  have he2 : e ≫ pullback.snd q (yoneda.map (𝟙 U)) = q := pullback.lift_snd _ _ _
  have hfst : pullback.fst q (yoneda.map (𝟙 U)) ≫ e =
      𝟙 (pullback q (yoneda.map (𝟙 U))) := by
    apply pullback.hom_ext
    · rw [Category.assoc, he1, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, he2, pullback.condition, hm, Category.comp_id, Category.id_comp]
  have hIso : IsIso e := ⟨pullback.fst q (yoneda.map (𝟙 U)), he1, hfst⟩
  have hmap : Points.map q = Points.map (pullback.snd q (yoneda.map (𝟙 U))) ∘ Points.map e := by
    funext x
    exact (by rw [he2] : Points.map q x =
      Points.map (e ≫ pullback.snd q (yoneda.map (𝟙 U))) x).trans (pointsMap_comp e _ x)
  rw [hmap]
  exact IsClosedMap.comp (hq U (𝟙 U)) (isClosedMap_points_of_iso e)

end HodgeAtoms.Stack

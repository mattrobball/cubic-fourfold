module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι map)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {A B B' E E' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}

/-- A comparison between two composites is natural on total categories. -/
theorem coGrothendieckMapIso_naturality_comp (α : A ⟶ B) (β : B ⟶ E) (α' : A ⟶ B') (β' : B' ⟶ E)
    (i : α ≫ β ≅ α' ≫ β') {x y : A.CoGrothendieck} (k : x ⟶ y) :
    (map β).map ((map α).map k) ≫ (coGrothendieckMapIso i).hom.app y =
      (coGrothendieckMapIso i).hom.app x ≫ (map β').map ((map α').map k) := by
  have h := (coGrothendieckMapIso i).hom.naturality k
  rw [coGrothendieckMap_comp_map α β k, coGrothendieckMap_comp_map α' β' k] at h
  exact h

/-- A comparison from a composite to one map is natural on total categories. -/
theorem coGrothendieckMapIso_naturality_left (α : A ⟶ B) (β : B ⟶ E) (γ : A ⟶ E)
    (i : α ≫ β ≅ γ) {x y : A.CoGrothendieck} (k : x ⟶ y) :
    (map β).map ((map α).map k) ≫ (coGrothendieckMapIso i).hom.app y =
      (coGrothendieckMapIso i).hom.app x ≫ (map γ).map k := by
  have h := (coGrothendieckMapIso i).hom.naturality k
  rw [coGrothendieckMap_comp_map α β k] at h
  exact h

/-- A comparison from the identity to a composite is natural on total categories. -/
theorem coGrothendieckMapIso_naturality_id (α : A ⟶ B) (β : B ⟶ A)
    (i : 𝟙 A ≅ α ≫ β) {x y : A.CoGrothendieck} (k : x ⟶ y) :
    k ≫ (coGrothendieckMapIso i).hom.app y =
      (coGrothendieckMapIso i).hom.app x ≫ (map β).map ((map α).map k) := by
  have h := (coGrothendieckMapIso i).hom.naturality k
  rw [Pseudofunctor.CoGrothendieck.map_id_map, coGrothendieckMap_comp_map α β k] at h
  exact h

end HodgeAtoms.Stack

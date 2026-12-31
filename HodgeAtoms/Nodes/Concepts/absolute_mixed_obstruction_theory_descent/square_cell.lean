module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

variable {P Q R D : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {a : P ⟶ Q} {b : Q ⟶ D} {c : P ⟶ R} {d : R ⟶ D}

/-- The component of the cell of a square at a point of its apex, as an arrow of the total
category of the common target between the two images of the point. -/
noncomputable def coGrothendieckCellComponent (θ : a ≫ b ≅ c ≫ d) (z : P.CoGrothendieck) :
    (map b).obj ((map a).obj z) ⟶ (map d).obj ((map c).obj z) :=
  (coGrothendieckMapIso θ).hom.app z

/-- The component of the cell at a point is the vertical arrow given by the cell at the fibre. -/
theorem coGrothendieckCellComponent_eq (θ : a ≫ b ≅ c ≫ d) (z : P.CoGrothendieck) :
    coGrothendieckCellComponent θ z = (Pseudofunctor.CoGrothendieck.ι D z.base).map
      ((θ.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) :=
  coGrothendieckMapIso_hom_app θ z

/-- The components of the cell of a square are natural on the total category of the apex. -/
theorem coGrothendieckCellComponent_naturality (θ : a ≫ b ≅ c ≫ d) {y z : P.CoGrothendieck}
    (f : y ⟶ z) :
    (map b).map ((map a).map f) ≫ coGrothendieckCellComponent θ z =
      coGrothendieckCellComponent θ y ≫ (map d).map ((map c).map f) := by
  have hn := (coGrothendieckMapIso θ).hom.naturality f
  rw [coGrothendieckMap_comp_map, coGrothendieckMap_comp_map] at hn
  exact hn

/-- The components of the cell of a square are isomorphisms. -/
instance coGrothendieckCellComponent_isIso (θ : a ≫ b ≅ c ≫ d) (z : P.CoGrothendieck) :
    IsIso (coGrothendieckCellComponent θ z) :=
  inferInstanceAs (IsIso ((coGrothendieckMapIso θ).hom.app z))

/-- The components of the cell of a square lie over identities. -/
theorem coGrothendieckCellComponent_base (θ : a ≫ b ≅ c ≫ d) (z : P.CoGrothendieck) :
    (coGrothendieckCellComponent θ z).base = 𝟙 z.base :=
  (congrArg Pseudofunctor.CoGrothendieck.Hom.base (coGrothendieckCellComponent_eq θ z)).trans
    (Pseudofunctor.CoGrothendieck.ι_map_base D z.base _)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

variable {B : Type*} [Category* B] (q : B)

variable {T : Type*} [Category* T]
  {F G : LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat} {α β : F ⟶ G}
  (σ : α ≅ β)

variable {r : F.CoGrothendieck ⥤ B} {s : G.CoGrothendieck ⥤ B}
  (hα : map α ⋙ s = r) (hβ : map β ⋙ s = r)

local notation "αq" => CostructuredArrow.map₂ (F := map α) (G := 𝟭 _)
  (eqToHom (Eq.trans hα (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "βq" => CostructuredArrow.map₂ (F := map β) (G := 𝟭 _)
  (eqToHom (Eq.trans hβ (Eq.symm (Functor.comp_id _)))) (𝟙 q)

/-- A vertical modification lifts to an isomorphism of functors on objects marked by an arrow
to the slice object. -/
@[blueprint "scalar_slice_modification"]
def scalarSliceModification
    (h : ∀ a : CostructuredArrow r q, s.map (totalModificationComponent σ a.left).hom ≫
      ((βq).obj a).hom =
        ((αq).obj a).hom) :
    αq ≅ βq :=
  NatIso.ofComponents
    (fun a => CostructuredArrow.isoMk (totalModificationComponent σ a.left) (h a)) (by
      intro a b f
      apply CostructuredArrow.hom_ext
      exact totalModificationComponent_naturality σ f.left)

end HodgeAtoms.Stack

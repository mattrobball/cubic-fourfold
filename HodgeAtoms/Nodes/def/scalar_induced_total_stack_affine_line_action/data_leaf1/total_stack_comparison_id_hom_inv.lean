module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_inv_hom
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdInv

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

/-- The forward identity comparison followed by its inverse is the identity. -/
@[blueprint "total_stack_comparison_id_hom_inv"]
theorem totalStack_comparison_id_hom_inv :
    ∀ (S : C) (e : Fibre(S)), totalStackMapIdHom P S e ≫ totalStackMapIdInv P S e = 𝟙 _ := by
  intro S e
  have hInvHom : totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e = 𝟙 _ :=
    totalStack_comparison_id_inv_hom P S e
  haveI hBaseIso : CategoryTheory.IsIso (totalStackMapIdInv P S e).base := by
    change CategoryTheory.IsIso ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base)
    exact inferInstance
  haveI hFiberIso : CategoryTheory.IsIso (totalStackMapIdInv P S e).fiber := by
    change CategoryTheory.IsIso
      ((pbId _ e.fiber).inv ≫ pbEq (ι_mapId_inv_cart S e.base).symm e.fiber ≫
        (pbComp ((ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base))
          (cartesianLift (F := X) e.base (𝟙 S)) e.fiber).hom)
    haveI h1 : CategoryTheory.IsIso (pbId _ e.fiber).inv :=
      CategoryTheory.Iso.isIso_inv _
    haveI h2 : CategoryTheory.IsIso
        (pbEq (ι_mapId_inv_cart S e.base).symm e.fiber) := inferInstance
    haveI h3 : CategoryTheory.IsIso
        (pbComp ((ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base))
          (cartesianLift (F := X) e.base (𝟙 S)) e.fiber).hom :=
      CategoryTheory.Iso.isIso_hom _
    have h23 : CategoryTheory.IsIso
        (pbEq (ι_mapId_inv_cart S e.base).symm e.fiber ≫
          (pbComp ((ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base))
            (cartesianLift (F := X) e.base (𝟙 S)) e.fiber).hom) :=
      CategoryTheory.IsIso.comp_isIso' h2 h3
    exact CategoryTheory.IsIso.comp_isIso' h1 h23
  haveI : CategoryTheory.IsIso (totalStackMapIdInv P S e) :=
    HodgeAtoms.Stack.coGrothendieck_hom_isIso_of_components (totalStackMapIdInv P S e)
  have hHomEqInv : totalStackMapIdHom P S e =
      CategoryTheory.inv (totalStackMapIdInv P S e) :=
    CategoryTheory.IsIso.eq_inv_of_hom_inv_id hInvHom
  rw [hHomEqInv]
  exact CategoryTheory.IsIso.inv_hom_id _

end HodgeAtoms.Stack

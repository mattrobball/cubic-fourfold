module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comp_hom_is_iso_components
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_hom_inv
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv

public section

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

set_option backward.isDefEq.respectTransparency false in
/-- The fiber component of the inverse composition comparison followed by the forward one is the identity, once the base component is identified with the identity. -/
@[blueprint "total_stack_comparison_comp_inv_hom_fiber"]
theorem totalStack_comparison_comp_inv_hom_fiber :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀))
    (hbase : (totalStackMapCompInv P g h e).base ≫
      (totalStackMapCompHom P g h e).base = 𝟙 _),
      (totalStackMapCompInv P g h e ≫ totalStackMapCompHom P g h e).fiber =
        (((ι X S₂).op.toPseudofunctor.comp P).mapId
          ⟨op ((totalStackMap P h).obj ((totalStackMap P g).obj e)).base⟩).inv.toNatTrans.app
          ((totalStackMap P h).obj ((totalStackMap P g).obj e)).fiber ≫
          eqToHom (congrArg
            (fun b => (((ι X S₂).op.toPseudofunctor.comp P).map b.op.toLoc).toFunctor.obj
              ((totalStackMap P h).obj ((totalStackMap P g).obj e)).fiber)
            hbase.symm) := by
  intro S₂ S₁ S₀ g h e hbase
  let f := totalStackMapCompHom P g h e
  let f_inv := totalStackMapCompInv P g h e
  have hcomponents := totalStack_comp_hom_isIso_components P g h e
  letI : IsIso f.base := hcomponents.1
  letI : IsIso f.fiber := hcomponents.2
  letI : IsIso f := coGrothendieck_hom_isIso_of_components f
  have hcomp : f_inv ≫ f = 𝟙 _ := by
    apply (cancel_epi f).1
    calc
      f ≫ (f_inv ≫ f) = (f ≫ f_inv) ≫ f := (Category.assoc _ _ _).symm
      _ = (𝟙 _) ≫ f := by rw [totalStack_comparison_comp_hom_inv P g h e]
      _ = f := Category.id_comp _
      _ = f ≫ 𝟙 _ := (Category.comp_id _).symm
  simpa [f, f_inv, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, hbase] using
    (Pseudofunctor.CoGrothendieck.Hom.congr hcomp)

end HodgeAtoms.Stack

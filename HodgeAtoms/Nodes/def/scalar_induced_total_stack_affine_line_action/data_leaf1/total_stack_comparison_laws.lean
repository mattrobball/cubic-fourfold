module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_hom_inv
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_inv_hom
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_natural
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_hom_inv
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_inv_hom
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_natural
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv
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

@[blueprint "total_stack_comparison_laws"]
theorem totalStack_comparison_laws :
    (∀ (S : C) (e : Fibre(S)), totalStackMapIdHom P S e ≫ totalStackMapIdInv P S e = 𝟙 _) ∧
    (∀ (S : C) (e : Fibre(S)), totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e = 𝟙 _) ∧
    (∀ (S : C) {e e' : Fibre(S)} (k : e ⟶ e'), (totalStackMap P (𝟙 S)).map k ≫ totalStackMapIdHom P S e' = totalStackMapIdHom P S e ≫ k) ∧
    (∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀)), totalStackMapCompHom P g h e ≫ totalStackMapCompInv P g h e = 𝟙 _) ∧
    (∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀)), totalStackMapCompInv P g h e ≫ totalStackMapCompHom P g h e = 𝟙 _) ∧
    (∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    {e e' : Fibre(S₀)} (k : e ⟶ e'), (totalStackMap P (h ≫ g)).map k ≫ totalStackMapCompHom P g h e' =
      totalStackMapCompHom P g h e ≫ (totalStackMap P h).map ((totalStackMap P g).map k)) := by
  exact ⟨totalStack_comparison_id_hom_inv P, totalStack_comparison_id_inv_hom P,
    totalStack_comparison_id_natural P, totalStack_comparison_comp_hom_inv P,
    totalStack_comparison_comp_inv_hom P, totalStack_comparison_comp_natural P⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_over_base
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms.Stack

universe w vc uc

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "zeroAction" => scalarSection false ≫ γ
local notation "σ₁" => nativeScalarOne L
local notation "σ₀" => nativeScalarZero L

@[blueprint "scalar_slice_native_unit_zero_component_projection"]
theorem nativeScalarUnitZeroComponents_project :
    (∀ a : Pseudofunctor.CoGrothendieck E,
      (πE).map (totalModificationComponent σ₁ a).hom =
        𝟙 ((πE).obj ((map (𝟙 E)).obj a))) ∧
    (∀ a : Pseudofunctor.CoGrothendieck E,
      (πE).map (totalModificationComponent σ₀ a).hom =
        𝟙 ((πE).obj ((map zeroAction).obj a))) := by
  constructor
  · intro a
    have hbase := (nativeScalarAction_over L).2.1 ⟨op a.base⟩ a.fiber
    simp only [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    set u₁ := ((nativeScalarOne L).hom.as.app ⟨op a.base⟩).toNatTrans.app a.fiber with hu₁
    refine (cgMap_ι_map (totalStackProj P) (c := a.base) (u := u₁)).trans ?_
    exact (congrArg ((Pseudofunctor.CoGrothendieck.ι X a.base).map) hbase).trans
      ((CategoryTheory.Functor.map_id (Pseudofunctor.CoGrothendieck.ι X a.base)
        a.fiber.base).trans rfl)
  · intro a
    have hbase := (nativeScalarAction_over L).2.2.1 ⟨op a.base⟩ a.fiber
    simp only [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    set u₀ := ((nativeScalarZero L).hom.as.app ⟨op a.base⟩).toNatTrans.app a.fiber with hu₀
    refine (cgMap_ι_map (totalStackProj P) (c := a.base) (u := u₀)).trans ?_
    exact (congrArg ((Pseudofunctor.CoGrothendieck.ι X a.base).map) hbase).trans
      ((CategoryTheory.Functor.map_id (Pseudofunctor.CoGrothendieck.ι X a.base)
        a.fiber.base).trans rfl)

end HodgeAtoms.Stack

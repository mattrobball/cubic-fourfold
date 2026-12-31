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

set_option quotPrecheck false

local notation "O" => (forget X).op ⋙ R
local notation "S" => scalarProdPseudofunctor O P
local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "fMul" => scalarMultiply ≫ γ
local notation "σₘ" => nativeScalarMul L

@[blueprint "scalar_slice_native_multiplication_component_projection"]
theorem nativeScalarMulComponent_project :
    ∀ a : Pseudofunctor.CoGrothendieck D₂,
      (πE).map (totalModificationComponent σₘ a).hom =
        𝟙 ((πE).obj ((map fMul).obj a)) := by
  intro a
  have hbase := (nativeScalarAction_over L).2.2.2 ⟨op a.base⟩ a.fiber
  simp only [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom,
    Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  set uₘ := ((nativeScalarMul L).hom.as.app ⟨op a.base⟩).toNatTrans.app a.fiber with huₘ
  refine (cgMap_ι_map (totalStackProj P) (c := a.base) (u := uₘ)).trans ?_
  exact (congrArg ((Pseudofunctor.CoGrothendieck.ι X a.base).map) hbase).trans
    ((CategoryTheory.Functor.map_id (Pseudofunctor.CoGrothendieck.ι X a.base)
      a.fiber.snd.snd.base).trans rfl)

end HodgeAtoms.Stack

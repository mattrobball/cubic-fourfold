module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget map mapCompIso)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ F)

set_option quotPrecheck false

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L
local notation "Dₑ" => scalarDomainMorphism (R := R) F.toStrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The unit law of the scalar comparison, on total categories. -/
theorem totalScalarOne_law (x : (totalStack P).CoGrothendieck) :
    (map Fₑ).map ((coGrothendieckMapIso (nativeScalarOne LP)).hom.app x) ≫
        (coGrothendieckMapIso (totalStackEquivariance LP LQ F K)).hom.app
          ((map (scalarSection (R := R) (P := P) true)).obj x) =
      (coGrothendieckMapIso (nativeScalarOne LQ)).hom.app ((map Fₑ).obj x) := by
  obtain ⟨T, e⟩ := x
  have h := congrArg (ι (totalStack Q) T).map (totalStackScalarComparison_one LP LQ F K ⟨op T⟩ e)
  have h' := ((ι (totalStack Q) T).map_comp _ _).symm.trans h
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  have h₁ := coGrothendieck_map_ι_map Fₑ T
    (((nativeScalarOne LP).hom.as.app ⟨op T⟩).toNatTrans.app e)
  exact (congrArg (· ≫ _) h₁).trans h'

set_option backward.isDefEq.respectTransparency false in
/-- The zero law of the scalar comparison, on total categories. -/
theorem totalScalarZero_law (x : (totalStack P).CoGrothendieck) :
    (map Fₑ).map ((coGrothendieckMapIso (nativeScalarZero LP)).hom.app x) ≫
        (coGrothendieckMapIso (totalStackZeroComparison LP LQ F K).val).hom.app
          ((map (totalStackProj P)).obj x) =
      (coGrothendieckMapIso (totalStackEquivariance LP LQ F K)).hom.app
          ((map (scalarSection (R := R) (P := P) false)).obj x) ≫
        (coGrothendieckMapIso (nativeScalarZero LQ)).hom.app ((map Fₑ).obj x) := by
  obtain ⟨T, e⟩ := x
  have h := congrArg (ι (totalStack Q) T).map (totalStackScalarComparison_zero LP LQ F K ⟨op T⟩ e)
  have h' := ((ι (totalStack Q) T).map_comp _ _).symm.trans
    (h.trans ((ι (totalStack Q) T).map_comp _ _))
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    coGrothendieckMapIso_hom_app]
  have h₁ := coGrothendieck_map_ι_map Fₑ T
    (((nativeScalarZero LP).hom.as.app ⟨op T⟩).toNatTrans.app e)
  exact (congrArg (· ≫ _) h₁).trans h'

end HodgeAtoms.Stack

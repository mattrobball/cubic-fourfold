module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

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

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "πD" => map prE ⋙ πE
local notation "πD₂" => map prD ⋙ πD

set_option backward.isDefEq.respectTransparency false in
/-- For `P : LocallyDiscrete ((X.CoGrothendieck)ᵒᵖ) ⥤ᵖ Cat` and an object
`a = (T, ((s,x), (y,p), θ))` in the native two-fibre product `D`, retain `T`
and `y` and send it to `((T,y),(s,p))` in the total category of the scalar
product pseudofunctor `S`. -/
abbrev scalarDomainComparisonObj (a : (D).CoGrothendieck) : (S).CoGrothendieck :=
  ⟨⟨a.base, a.fiber.snd.base⟩, (a.fiber.fst.1, a.fiber.snd.fiber)⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_domain_scalar_arrow"]
theorem scalarDomainComparison_scalar {a b : (D).CoGrothendieck} (f : a ⟶ b) :
    a.fiber.fst.1.as =
      R.map ((totalStackComparison P).map ((map prE).map f)).base.base.op b.fiber.fst.1.as := by
  cases f with
  | mk base fiber =>
      have hscalar : a.fiber.fst.1.as =
          (((TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).map
            base.op.toLoc).toFunctor.obj b.fiber).fst.1.as :=
        Discrete.eq_of_hom fiber.fst.1
      have hmap :
          (((TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).map
            base.op.toLoc).toFunctor.obj b.fiber).fst.1.as =
              R.map base.op b.fiber.fst.1.as := by
        rfl
      rw [hmap] at hscalar
      simpa [totalStackComparison, totalStackComparisonHom,
        Pseudofunctor.CoGrothendieck.map] using hscalar

end HodgeAtoms.Stack

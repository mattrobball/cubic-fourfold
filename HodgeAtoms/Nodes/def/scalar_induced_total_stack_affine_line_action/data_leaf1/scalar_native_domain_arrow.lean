module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "B" T => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp
  (scalarProdPseudofunctor ((forget X).op ⋙ R) P))

set_option backward.isDefEq.respectTransparency false in
def scalarActionDomainObj (T : C) (a : (D).obj ⟨op T⟩) : B T :=
  ⟨a.snd.base, (a.fst.1, a.snd.fiber)⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_domain_arrow"]
def scalarActionDomainMap (T : C) {a b : (D).obj ⟨op T⟩} (k : a ⟶ b) :
    scalarActionDomainObj T a ⟶ scalarActionDomainObj T b :=
  { base := k.snd.base
    fiber :=
      (Discrete.eqToHom (by
        change a.fst.1.as = R.map ((forget X).map ((ι X T).map k.snd.base)).op b.fst.1.as
        rw [Pseudofunctor.CoGrothendieck.forget_map, Pseudofunctor.CoGrothendieck.ι_map_base]
        exact (Discrete.eq_of_hom k.fst.1).trans (R.map_id_apply (op T) b.fst.1.as).symm),
        k.snd.fiber) }

end HodgeAtoms.Stack

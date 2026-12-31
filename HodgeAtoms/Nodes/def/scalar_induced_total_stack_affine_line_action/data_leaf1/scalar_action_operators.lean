module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift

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

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)
set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
def scalarSection (one : Bool) : totalStack P ⟶ D :=
  scalarDomainLift (𝟙 (totalStack P)) (fun _ _ => if one then 1 else 0)
    (fun _ {_ _} _ => rfl) (fun f _ => by cases one <;> simp)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_operators"]
def scalarMultiply : D₂ ⟶ D :=
  scalarDomainLift (prD ≫ prE) (fun _ a => a.fst.1.as * a.snd.fst.1.as)
    (fun _ {_ _} k => congrArg₂ (· * ·) (Discrete.eq_of_hom k.fst.1)
      (Discrete.eq_of_hom k.snd.fst.1))
    (fun f a => map_mul (R.map f.as).hom a.fst.1.as a.snd.fst.1.as)

set_option backward.isDefEq.respectTransparency false in
def scalarIterate (action : D ⟶ totalStack P) : D₂ ⟶ D :=
  let innerD : D₂ ⟶ D := prD
  scalarDomainLift (innerD ≫ action) (fun _ a => a.fst.1.as)
    (fun _ {_ _} k => Discrete.eq_of_hom k.fst.1) (fun _ _ => rfl)

end HodgeAtoms.Stack

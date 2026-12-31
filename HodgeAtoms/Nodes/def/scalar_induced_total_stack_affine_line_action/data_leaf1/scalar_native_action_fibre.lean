module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_domain_functoriality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site_public.scalarActionOnSite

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
def scalarActionDomainFibre (T : C) : (D).obj ⟨op T⟩ ⥤ B T where
  obj := scalarActionDomainObj T
  map := scalarActionDomainMap T
  map_id := scalarActionDomainMap_laws.1 T
  map_comp := scalarActionDomainMap_laws.2 T

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_action_fibre"]
def nativeScalarActionApp (T : C) : (D).obj ⟨op T⟩ ⥤ (totalStack P).obj ⟨op T⟩ :=
  scalarActionDomainFibre T ⋙ Pseudofunctor.CoGrothendieck.map
    ((ι X T).op.toPseudofunctor.whiskerLeft (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))

set_option backward.isDefEq.respectTransparency false in
def nativeScalarRestrictionApp {T T' : C} (f : T' ⟶ T) (a : (D).obj ⟨op T⟩) :
    (((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').obj a ≅
      (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).obj a :=
  (ι ((ι X T').op.toPseudofunctor.comp P) ((X.map f.op.toLoc).toFunctor.obj a.snd.base)).mapIso
    ((L.scalarRestriction (cartesianLift (F := X) a.snd.base f) a.fst.1.as).symm.app a.snd.fiber)

end HodgeAtoms.Stack

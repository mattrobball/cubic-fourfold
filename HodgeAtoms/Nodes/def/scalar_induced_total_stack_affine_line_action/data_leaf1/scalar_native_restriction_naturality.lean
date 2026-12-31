module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_naturality_fiber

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
@[blueprint "scalar_native_restriction_naturality"]
theorem nativeScalarRestriction_naturality {T T' : C} (f : T' ⟶ T)
    {a b : (D).obj ⟨op T⟩} (k : a ⟶ b) :
    (((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
        (nativeScalarRestrictionApp L f b).hom =
      (nativeScalarRestrictionApp L f a).hom ≫
        (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k := by
  have hSnd : (((D).map f.op.toLoc).toFunctor.map k).snd =
      ((totalStack P).map f.op.toLoc).toFunctor.map k.snd := rfl
  have hBase : (((D).map f.op.toLoc).toFunctor.map k).snd.base =
      (X.map f.op.toLoc).toFunctor.map k.snd.base := by
    rw [hSnd]
    rfl
  have hActionBase {U : C} {a b : (D).obj ⟨op U⟩} (q : a ⟶ b) :
      ((nativeScalarActionApp L U).map q).base = q.snd.base := by
    rfl
  have hTotalBase {a b : (D).obj ⟨op T⟩} (q : a ⟶ b) :
      (((totalStack P).map f.op.toLoc).toFunctor.map
        ((nativeScalarActionApp L T).map q)).base =
        (X.map f.op.toLoc).toFunctor.map q.snd.base := by
    change (totalStackMapHom P f ((nativeScalarActionApp L T).map q)).base = _
    rfl
  have hbase :
      ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
          (nativeScalarRestrictionApp L f b).hom).base =
        ((nativeScalarRestrictionApp L f a).hom ≫
          (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    simp [nativeScalarRestrictionApp, Pseudofunctor.CoGrothendieck.ι_map_base,
      Category.comp_id, Category.id_comp]
    rw [hActionBase, hBase, hTotalBase]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hfiber := nativeScalarRestriction_naturality_fiber L f k hbase
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase hfiber

set_option backward.isDefEq.respectTransparency false in
def nativeScalarRestriction {T T' : C} (f : T' ⟶ T) :
    ((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T' ≅
      nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor :=
  NatIso.ofComponents (nativeScalarRestrictionApp L f)
    (fun k => nativeScalarRestriction_naturality L f k)

end HodgeAtoms.Stack

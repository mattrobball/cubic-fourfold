module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

theorem representableWith_comparisonLift
    {A B S T : SchPseudofunctor.{u}} (f : A ⟶ S) (g : B ⟶ S) (a : T ⟶ A) (b : T ⟶ B)
    (c : a ≫ f ≅ b ≫ g) (r : T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} f g)
    (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} f g ≅ a)
    (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f g ≅ b)
    (he : whiskerRightIso ex f ≪≫ c =
        associator r (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} f g) f ≪≫
          whiskerLeftIso r (twoFibreProductComm.{u,u+1} f g) ≪≫
            (associator r (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f g) g).symm ≪≫
              whiskerRightIso es g)
    {P : BaseHomProperty.{u}} (hr : IsRepresentableWith P r) :
    IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.lift.{u+1,u} f g a b c) := by
  refine isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.isoMk.{u+1,u} f g
    (ex ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} f g a b c).symm)
    (es ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u+1,u} f g a b c).symm) ?_) hr
  have hh := congrArg Iso.hom he
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hh
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight,
    TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  rw [← Category.assoc (ex.hom ▷ f), hh]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack

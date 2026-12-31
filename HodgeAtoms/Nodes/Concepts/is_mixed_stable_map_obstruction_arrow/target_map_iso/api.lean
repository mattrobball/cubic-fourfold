module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

universe u

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pointwise 2-cell compatibility for `twoFibreProductStackEquivOfIsoLeft epp`. -/
theorem twoFibreProductStackEquivOfIsoLeft_pointwise_compat
    {M B C : StackInGroupoids.{u}}
    (pp₁ pp₂ : StackInGroupoids.Hom M B) (qq : StackInGroupoids.Hom C B)
    (epp : Cell(M, B; pp₁, pp₂))
    (eCell : Cell(twoFibreProductStack pp₁ qq, M;
      (show StackInGroupoids.Hom (twoFibreProductStack pp₁ qq) (twoFibreProductStack pp₂ qq) from
        twoFibreProductStackEquivOfIsoLeft (q := qq) epp).vcomp
        (show StackInGroupoids.Hom (twoFibreProductStack pp₂ qq) M from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pp₂ qq),
      (show StackInGroupoids.Hom (twoFibreProductStack pp₁ qq) M from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pp₁ qq).vcomp
        (Pseudofunctor.StrongTrans.id (St M))))
    (heCell_eq : eCell =
      twoFibreProductStackEquivOfIsoLeft_comp_fst (q := qq) epp ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor
          (show StackInGroupoids.Hom (twoFibreProductStack pp₁ qq) M from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pp₁ qq)).symm) :
    let U₁ := twoFibreProductStack pp₁ qq
    let π₁ : StackInGroupoids.Hom U₁ M := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pp₁ qq
    let ρ₁ : StackInGroupoids.Hom U₁ C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pp₁ qq
    let π₂ : StackInGroupoids.Hom (twoFibreProductStack pp₂ qq) M :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pp₂ qq
    let ρ₂ : StackInGroupoids.Hom (twoFibreProductStack pp₂ qq) C :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pp₂ qq
    let θ : StackInGroupoids.Hom U₁ (twoFibreProductStack pp₂ qq) :=
      twoFibreProductStackEquivOfIsoLeft (q := qq) epp
    let eρ : Cell(U₁, C; θ.vcomp ρ₂, ρ₁) := twoFibreProductStackEquivOfIsoLeft_comp_snd (q := qq) epp
    let pT : StackInGroupoids.Hom M B := (Pseudofunctor.StrongTrans.id (St M)).vcomp pp₂
    let pV : StackInGroupoids.Hom U₁ C := θ.vcomp ρ₂
    let e_pp : Cell(M, B; (Pseudofunctor.StrongTrans.id (St M)).vcomp pp₁,
        pT.vcomp (Pseudofunctor.StrongTrans.id (St B))) :=
      Pseudofunctor.StrongTrans.leftUnitor pp₁ ≪≫ epp ≪≫
        (Pseudofunctor.StrongTrans.leftUnitor pp₂).symm ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor pT).symm
    let e_ρ : Cell(U₁, C; (Pseudofunctor.StrongTrans.id (St U₁)).vcomp ρ₁,
        pV.vcomp (Pseudofunctor.StrongTrans.id (St C))) :=
      Pseudofunctor.StrongTrans.leftUnitor ρ₁ ≪≫ eρ.symm ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor pV).symm
    let eT : Cell(U₁, B; π₁.vcomp pT, pV.vcomp qq) :=
      (Pseudofunctor.StrongTrans.associator π₁ (Pseudofunctor.StrongTrans.id (St M)) pp₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eCell.symm pp₂ ≪≫
        Pseudofunctor.StrongTrans.associator θ π₂ pp₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) θ
          (twoFibreProductComm.{u, u + 1, u, u + 1} pp₂ qq) ≪≫
        (Pseudofunctor.StrongTrans.associator θ ρ₂ qq).symm
    ∀ T x,
      (e_pp.hom.as.app T).toNatTrans.app ((π₁.app T).toFunctor.obj x) ≫
        (eT.hom.as.app T).toNatTrans.app x =
      ((twoFibreProductComm.{u, u + 1, u, u + 1} pp₁ qq).hom.as.app T).toNatTrans.app x ≫
        (qq.app T).toFunctor.map ((e_ρ.hom.as.app T).toNatTrans.app x) := by
  intro U₁ π₁ ρ₁ π₂ ρ₂ θ eρ pT pV e_pp e_ρ eT T x
  subst heCell_eq
  let x' : Limits.CategoricalPullback (pp₁.app T).toFunctor (qq.app T).toFunctor := x
  have he_pp_app : (e_pp.hom.as.app T).toNatTrans.app x'.fst =
      (epp.hom.as.app T).toNatTrans.app x'.fst := by
    change 𝟙 _ ≫ (epp.hom.as.app T).toNatTrans.app x'.fst ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have heT_app : (eT.hom.as.app T).toNatTrans.app x' =
      (epp.inv.as.app T).toNatTrans.app x'.fst ≫ x'.iso.hom := by
    change 𝟙 _ ≫ (pp₂.app T).toFunctor.map (𝟙 x'.fst ≫ 𝟙 x'.fst) ≫ 𝟙 _ ≫
        ((epp.inv.as.app T).toNatTrans.app x'.fst ≫ x'.iso.hom) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
    rw [(pp₂.app T).toFunctor.map_id, Category.id_comp]
  have he_ρ_app : (e_ρ.hom.as.app T).toNatTrans.app x' = 𝟙 x'.snd := by
    change 𝟙 x'.snd ≫ 𝟙 x'.snd ≫ 𝟙 x'.snd = 𝟙 x'.snd
    simp only [Category.id_comp]
  have hid : (epp.hom.as.app T).toNatTrans.app x'.fst ≫
      (epp.inv.as.app T).toNatTrans.app x'.fst = 𝟙 _ :=
    congrArg (fun t => (t.as.app T).toNatTrans.app x'.fst) epp.hom_inv_id
  change (e_pp.hom.as.app T).toNatTrans.app x'.fst ≫ (eT.hom.as.app T).toNatTrans.app x' =
    x'.iso.hom ≫ (qq.app T).toFunctor.map ((e_ρ.hom.as.app T).toNatTrans.app x')
  rw [he_pp_app, heT_app, he_ρ_app, (qq.app T).toFunctor.map_id, Category.comp_id,
    ← Category.assoc, hid]
  exact Category.id_comp x'.iso.hom

end HodgeAtoms.Stack

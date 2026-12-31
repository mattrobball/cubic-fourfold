module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.Stack.Basic
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

universe u

/-- Pulling the first projection back to a test object cancels the intermediate moduli
object. The comparison uses the inverse of the first square's commutation cell. -/
theorem twoFibreProductLift_pasted_isEquivalence
    {M N C T : SchPseudofunctor.{u}} (p : M ⟶ N) (q : C ⟶ N) (g : T ⟶ M)
    (h : T ⟶ N) (γ : g ≫ p ≅ h) :
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let ρ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let r := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g
    let s := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g
    let θ : (r ≫ ρ) ≫ q ≅ s ≫ h :=
      Pseudofunctor.StrongTrans.associator r ρ q ≪≫
      Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} p q).symm ≪≫
      (Pseudofunctor.StrongTrans.associator r π p).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} π g) p ≪≫
      Pseudofunctor.StrongTrans.associator s g p ≪≫ Bicategory.whiskerLeftIso s γ
    ∀ t : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((twoFibreProductLift.{u, u + 1, u, u + 1} q h (r ≫ ρ) s θ).app t).toFunctor.IsEquivalence := by
  intro π ρ r s θ t
  rw [twoFibreProductLift_app_eq_squareComparison]
  let P := (p.app t).toFunctor
  let Q := (q.app t).toFunctor
  let G := (g.app t).toFunctor
  let A := CategoricalPullback.π₁ P Q
  let B := CategoricalPullback.π₂ P Q
  let R := CategoricalPullback.π₁ A G
  let S := CategoricalPullback.π₂ A G
  let α : R ⋙ A ≅ S ⋙ G := (CategoricalPullback.catCommSq A G).iso
  let β : B ⋙ Q ≅ A ⋙ P := (CategoricalPullback.catCommSq P Q).iso.symm
  have hswap : CategoricalPullback.swap P Q = squareComparison B A Q P β := by
    refine Functor.hext (fun x => CategoricalPullback.swap_obj P Q x) ?_
    intro x y m
    exact CategoricalPullback.swap_map_heq P Q m
  have : (squareComparison B A Q P β).IsEquivalence := by
    rw [← hswap]
    infer_instance
  have hrect : (squareComparison (R ⋙ B) S Q (G ⋙ P)
      (pasteFiller R S A G α B Q P β)).IsEquivalence := by
    apply (isEquivalence_squareComparison_paste_iff R S A G α B Q P β).2
    change (𝟭 (CategoricalPullback A G)).IsEquivalence
    infer_instance
  let H := (h.app t).toFunctor
  let δ : G ⋙ P ≅ H := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ t)
  refine (isEquivalence_squareComparison_iff_of_transfer (R ⋙ B) S Q (G ⋙ P)
    (pasteFiller R S A G α B Q P β) S Q H
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ t))
    (𝟭 _) (𝟭 _) (Iso.refl S) (Iso.refl Q) δ.symm ?_).mp hrect
  intro x
  simp only [δ, Iso.symm_inv, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, pasteFiller_hom_app]
  have left : (θ.hom.as.app t).toNatTrans.app x =
      x.fst.iso.inv ≫ P.map x.iso.hom ≫ (γ.hom.as.app t).toNatTrans.app x.snd := by
    change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p q).inv.as.app t).toNatTrans.app x.fst ≫
        𝟙 _ ≫ P.map (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} π g).hom.as.app t).toNatTrans.app x) ≫
        𝟙 _ ≫ (γ.hom.as.app t).toNatTrans.app x.snd = _
    erw [TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app.{u + 1, u} p q t x.fst,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} π g t x]
    simp only [Category.id_comp]
    erw [Category.id_comp]
    rfl
  rw [left]
  have hd : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ t)).hom.app (S.obj x) =
      (γ.hom.as.app t).toNatTrans.app x.snd := by
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  erw [hd]
  change _ = 𝟙 (Q.obj (B.obj (R.obj x))) ≫ (x.fst.iso.inv ≫ P.map x.iso.hom) ≫
    (γ.hom.as.app t).toNatTrans.app x.snd ≫ H.map (𝟙 x.snd)
  simp only [Category.id_comp]
  erw [H.map_id x.snd, Category.comp_id]
  exact (Category.assoc x.fst.iso.inv (P.map x.iso.hom)
    ((γ.hom.as.app t).toNatTrans.app x.snd)).symm

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Transfer of representable étaleness back along two bicategory
equivalences postcomposed in succession. -/
private theorem repEtale_of_comp_equiv_inv {A B C D : SchPseudofunctor.{u}}
    {r : A ⟶ B} {e1 : Bicategory.Equivalence B C} {e2 : Bicategory.Equivalence C D}
    (hcomp : IsRepresentableWith (HoldsViaSome @Etale)
      (((r.vcomp (e1.hom.vcomp e2.hom)).vcomp e2.inv).vcomp e1.inv)) :
  IsRepresentableWith (HoldsViaSome @Etale) r := by
  let compR : A ⟶ B := (((r.vcomp (e1.hom.vcomp e2.hom)).vcomp e2.inv).vcomp e1.inv)
  let isoR : compR ≅ r :=
    Bicategory.associator (r ≫ (e1.hom ≫ e2.hom)) e2.inv e1.inv ≪≫
      Bicategory.associator r (e1.hom ≫ e2.hom) (e2.inv ≫ e1.inv) ≪≫
      Bicategory.whiskerLeftIso r (Bicategory.associator e1.hom e2.hom (e2.inv ≫ e1.inv)) ≪≫
      Bicategory.whiskerLeftIso r
        (Bicategory.whiskerLeftIso e1.hom (Bicategory.associator e2.hom e2.inv e1.inv).symm) ≪≫
      Bicategory.whiskerLeftIso r
        (Bicategory.whiskerLeftIso e1.hom (Bicategory.whiskerRightIso e2.unit.symm e1.inv)) ≪≫
      Bicategory.whiskerLeftIso r
        (Bicategory.whiskerLeftIso e1.hom (Bicategory.leftUnitor e1.inv)) ≪≫
      Bicategory.whiskerLeftIso r e1.unit.symm ≪≫
      Bicategory.rightUnitor r
  exact isRepresentableWith_of_iso isoR hcomp

/-- Transfer of representable étaleness back along two bicategory
equivalences postcomposed in succession, stated with the hom
transformations named separately. -/
private theorem repEtale_of_comp_equiv_inv' {A B C D : SchPseudofunctor.{u}}
    {r : A ⟶ B} {η1 : B ⟶ C} {e1 : Bicategory.Equivalence B C}
    {η2 : C ⟶ D} {e2 : Bicategory.Equivalence C D}
    (h1 : e1.hom = η1) (h2 : e2.hom = η2)
    (hcomp : IsRepresentableWith (HoldsViaSome @Etale)
      (((r.vcomp (η1.vcomp η2)).vcomp e2.inv).vcomp e1.inv)) :
    IsRepresentableWith (HoldsViaSome @Etale) r := by
  subst h1
  subst h2
  exact repEtale_of_comp_equiv_inv hcomp

/-- The structure isomorphism of the flat base-changed lift at a point is the
pasted cell component. -/
private theorem specLift_iso_hom {D0 X0 T0 U0 V0 : SchPseudofunctor.{u}}
    {d0 : D0 ⟶ X0} {tX0 : U0 ⟶ X0} {p0 : X0 ⟶ T0} {b0 : U0 ⟶ V0} {v0 : V0 ⟶ T0}
    (θ : tX0 ≫ p0 ≅ b0 ≫ v0) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0).obj W) :
    (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d0 ≫ p0) v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
                (Bicategory.associator _ _ _).symm)).app W).toFunctor.obj k).iso.hom =
      (p0.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd := by
  have h1 : (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d0 ≫ p0) v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
                (Bicategory.associator _ _ _).symm)).app W).toFunctor.obj k).iso.hom =
      ((((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
                (Bicategory.associator _ _ _).symm).hom.as.app W).toNatTrans.app k) :=
    TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
  rw [h1]
  simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, twoFibreProductComm]
  change 𝟙 _ ≫ (p0.app W).toFunctor.map k.iso.hom ≫ 𝟙 _ ≫
    (θ.hom.as.app W).toNatTrans.app k.snd ≫ 𝟙 _ = _
  repeat' erw [CategoryTheory.Category.comp_id]
  repeat' erw [CategoryTheory.Category.id_comp]

/-- The structure isomorphism of the nested cone lift at a point is the pasted
cell component. -/
private theorem coneLift_iso_hom {D0 X0 S0 T0 U0 V0 : SchPseudofunctor.{u}}
    {d0 : D0 ⟶ X0} {tX0 : U0 ⟶ X0} {f0 : D0 ⟶ S0} {a0 : S0 ⟶ T0}
    {p0 : X0 ⟶ T0} {b0 : U0 ⟶ V0} {v0 : V0 ⟶ T0}
    (Φ : f0 ≫ a0 ≅ d0 ≫ p0) (θ : tX0 ≫ p0 ≅ b0 ≫ v0)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0).obj W) :
    (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        (Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
          (Bicategory.associator _ _ _).symm)).app W).toFunctor.obj k).iso.hom =
      (Φ.hom.as.app W).toNatTrans.app k.fst ≫ (p0.app W).toFunctor.map k.iso.hom ≫
        (θ.hom.as.app W).toNatTrans.app k.snd := by
  have h1 : (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        (Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
          (Bicategory.associator _ _ _).symm)).app W).toFunctor.obj k).iso.hom =
      (((Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
          (Bicategory.associator _ _ _).symm).hom.as.app W).toNatTrans.app k) :=
    TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
  rw [h1]
  simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
    Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, twoFibreProductComm]
  change 𝟙 _ ≫ (Φ.hom.as.app W).toNatTrans.app k.fst ≫ 𝟙 _ ≫
    (p0.app W).toFunctor.map k.iso.hom ≫ 𝟙 _ ≫
    (θ.hom.as.app W).toNatTrans.app k.snd ≫ 𝟙 _ = _
  repeat' erw [CategoryTheory.Category.comp_id]
  repeat' erw [CategoryTheory.Category.id_comp]

/-- Component form of the coherence equation for the left transport
equivalence, at a point of the nested source pulled back along the pasting
equivalence. -/
private theorem twoFibreProductLeftEquiv_iso_hom_comp {D0 X0 S0 T0 U0 V0 : SchPseudofunctor.{u}}
    {d0 : D0 ⟶ X0} {tX0 : U0 ⟶ X0} {f0 : D0 ⟶ S0} {a0 : S0 ⟶ T0}
    {p0 : X0 ⟶ T0} {b0 : U0 ⟶ V0} {v0 : V0 ⟶ T0}
    (Φ : f0 ≫ a0 ≅ d0 ≫ p0) (θ : tX0 ≫ p0 ≅ b0 ≫ v0)
    (eTrans : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0))
    (fstCompat : eTrans.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d0 ≫ p0) v0 ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f0 ≫ a0) v0 ≫
        (Bicategory.Equivalence.id D0).hom)
    (sndCompat : eTrans.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d0 ≫ p0) v0 ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f0 ≫ a0) v0)
    (hCoh : (Bicategory.associator eTrans.hom
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d0 ≫ p0) v0) (d0 ≫ p0) ≪≫
      Bicategory.whiskerLeftIso eTrans.hom (twoFibreProductComm.{u, u + 1} (d0 ≫ p0) v0) ≪≫
      (Bicategory.associator eTrans.hom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d0 ≫ p0) v0) v0).symm ≪≫
      Bicategory.whiskerRightIso sndCompat v0) =
    (Bicategory.whiskerRightIso fstCompat (d0 ≫ p0) ≪≫
      Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f0 ≫ a0) v0)
        (Bicategory.Equivalence.id D0).hom (d0 ≫ p0) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f0 ≫ a0) v0)
        (Bicategory.leftUnitor _ ≪≫ Φ.symm) ≪≫
      twoFibreProductComm.{u, u + 1} (f0 ≫ a0) v0))
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0).obj W) :
    (((eTrans.hom).app W).toFunctor.obj ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0)).app W).toFunctor.obj ((((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)) (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm)).app W).toFunctor.obj k))).iso.hom ≫
        (v0.app W).toFunctor.map ((sndCompat.hom.as.app W).toNatTrans.app ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0)).app W).toFunctor.obj ((((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)) (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm)).app W).toFunctor.obj k))) =
      ((d0 ≫ p0).app W).toFunctor.map ((fstCompat.hom.as.app W).toNatTrans.app ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0)).app W).toFunctor.obj ((((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)) (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm)).app W).toFunctor.obj k))) ≫
        (Φ.inv.as.app W).toNatTrans.app k.fst ≫ ((((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm))).app W).toFunctor.obj k).iso.hom := by
  let eCone : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) ≫ a0 ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ≫ v0 :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
      (Bicategory.associator _ _ _).symm
  let c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 v0 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone
  let eR : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0 ≅
      c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0 :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 _ _ eCone).symm
  let r : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR
  let PRPF : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0 :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0
  have h1 : Bicategory.whiskerLeftIso eTrans.hom
        (twoFibreProductComm.{u, u + 1} (d0 ≫ p0) v0) =
      (Bicategory.associator _ _ _).symm ≪≫
        (Bicategory.whiskerRightIso fstCompat (d0 ≫ p0) ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f0 ≫ a0) v0)
            (Bicategory.leftUnitor _ ≪≫ Φ.symm) ≪≫
          twoFibreProductComm.{u, u + 1} (f0 ≫ a0) v0) ≪≫
        (Bicategory.whiskerRightIso sndCompat v0).symm ≪≫
        Bicategory.associator eTrans.hom _ v0 := by
    apply Iso.ext
    have hh := congrArg Iso.hom hCoh
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Bicategory.whiskerLeftIso_inv] at hh ⊢
    rw [← hh]
    simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc,
      Bicategory.inv_hom_whiskerRight_assoc, CategoryTheory.Category.comp_id,
      CategoryTheory.Category.id_comp]
  have hsnd : (sndCompat.inv.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) ≫
      (sndCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) = 𝟙 _ := by
    have hh := congrArg (fun m => (m.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) sndCompat.inv_hom_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom₂.comp_app] at hh
    exact hh
  have hh := congrArg (fun e : (eTrans.hom ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d0 ≫ p0) v0 ≫ (d0 ≫ p0))) ≅ (eTrans.hom ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d0 ≫ p0) v0 ≫ v0)) => (e.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) h1
  simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
    Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, twoFibreProductComm,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app] at hh
  have hsq : ((((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))).iso.hom =
      (a0.app W).toFunctor.map (((r.app W).toFunctor.obj k).iso.hom) ≫
        (((r.app W).toFunctor.obj k).snd).iso.hom := by
    have h1' : ((((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso.{u + 1, u} a0 v0 f0).hom.as.app W).toNatTrans.app
          (((r).app W).toFunctor.obj k) :=
      TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
    rw [h1']
    exact TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app.{u + 1, u} a0 v0 f0 W _
  have heR : (((r.app W).toFunctor.obj k).iso.hom) = 𝟙 _ := rfl
  change (((eTrans.hom).app W).toFunctor.obj (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))).iso.hom =
      𝟙 _ ≫ (((d0 ≫ p0).app W).toFunctor.map ((fstCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) ≫
        𝟙 _ ≫ (𝟙 _ ≫ (Φ.inv.as.app W).toNatTrans.app k.fst) ≫
        (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)).iso.hom) ≫
      (v0.app W).toFunctor.map ((sndCompat.inv.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) ≫
      𝟙 _ at hh
  rw [hsq, heR] at hh
  erw [CategoryTheory.Functor.map_id] at hh
  simp only [CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
    eqToHom_refl, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hh
  have heCone : ((c.app W).toFunctor.obj k).iso.hom =
        (Φ.hom.as.app W).toNatTrans.app k.fst ≫ (p0.app W).toFunctor.map k.iso.hom ≫
          (θ.hom.as.app W).toNatTrans.app k.snd :=
      coneLift_iso_hom Φ θ W k
  have hh2 := congrArg (fun m => m ≫
    (v0.app W).toFunctor.map ((sndCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)))) hh
  exact hh2.trans (by
    repeat' erw [CategoryTheory.Category.assoc]
    erw [← CategoryTheory.Functor.map_comp, hsnd, CategoryTheory.Functor.map_id]
    repeat' erw [CategoryTheory.Category.comp_id]
    repeat' erw [CategoryTheory.Category.id_comp]
    rw [heCone]
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
      CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
      eqToHom_refl, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    rfl)

private theorem flattenNestedLift_aux {D0 X0 S0 T0 U0 V0 : SchPseudofunctor.{u}}
    {d0 : D0 ⟶ X0} {tX0 : U0 ⟶ X0} {f0 : D0 ⟶ S0} {a0 : S0 ⟶ T0}
    {p0 : X0 ⟶ T0} {b0 : U0 ⟶ V0} {v0 : V0 ⟶ T0}
    (Φ : f0 ≫ a0 ≅ d0 ≫ p0) (θ : tX0 ≫ p0 ≅ b0 ≫ v0)
    (hbc : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d0 ≫ p0) v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
                (Bicategory.associator _ _ _).symm))) :
    ∃ eTrans : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0),
      IsRepresentableWith (HoldsViaSome @Etale)
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
          (Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
            (Bicategory.associator _ _ _).symm))
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
          (Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
            (Bicategory.associator _ _ _).symm)).symm) ≫
        TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0 ≫
        eTrans.hom) := by
  let eCone : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) ≫ a0 ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ≫ v0 :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
      (Bicategory.associator _ _ _).symm
  let c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 v0 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone
  let eR : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0 ≅
      c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0 :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 _ _ eCone).symm
  let r : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR
  obtain ⟨eTrans, fstCompat, sndCompat, hCoh⟩ :=
    twoFibreProductLeftEquiv (f0 ≫ a0) (d0 ≫ p0) v0 (Bicategory.Equivalence.id D0)
      (Bicategory.leftUnitor _ ≪≫ Φ.symm)
  let PRPF : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0 :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0
  let Rflat : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0 :=
    r ≫ PRPF ≫ eTrans.hom
  let spec : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d0 ≫ p0) v0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
      ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
          Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
              (Bicategory.associator _ _ _).symm)
  have hspec : IsRepresentableWith (HoldsViaSome @Etale) spec := hbc
  let e1 : Rflat ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d0 ≫ p0) v0 ≅
      spec ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d0 ≫ p0) v0 :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _) ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ fstCompat) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.associator _ _ _) _ ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (f0 ≫ a0) v0 _ _ _)) _ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm
  let e2 : Rflat ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d0 ≫ p0) v0 ≅
      spec ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d0 ≫ p0) v0 :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _) ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ sndCompat) ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (f0 ≫ a0) v0 _ _ _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR) _ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a0 v0 _ _ eCone ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm
  let isoRflat : Rflat ≅ spec :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} (φ := Rflat) (ψ := spec)
      (d0 ≫ p0) v0 e1 e2
      (by
        ext W k
        have he1 : ((e1.hom.as.app W).toNatTrans.app k) =
            (fstCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) := by
          simp only [e1,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          change 𝟙 _ ≫ 𝟙 _ ≫ (fstCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR).hom.as.app W).toNatTrans.app k ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = _
          have hf10 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR).hom.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          have hf11 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          rw [hf10, hf11]
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
        have he2 : ((e2.hom.as.app W).toNatTrans.app k) =
            (sndCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) ≫
              ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a0 v0
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone).hom.as.app W).toNatTrans.app k := by
          simp only [e2,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          change 𝟙 _ ≫ 𝟙 _ ≫ (sndCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k)) ≫ 𝟙 _ ≫ 𝟙 _ ≫
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a0 v0).app W).toFunctor.map
              (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR).hom.as.app W).toNatTrans.app k)) ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a0 v0
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone).hom.as.app W).toNatTrans.app k ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = _
          have hfA : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR).hom.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          have hfB : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d0 ≫ p0) v0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          rw [hfA, hfB]
          erw [CategoryTheory.Functor.map_id]
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
        have hspec : ((spec.app W).toFunctor.obj k).iso.hom =
            (p0.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd :=
          specLift_iso_hom θ W k
        have heCone : ((c.app W).toFunctor.obj k).iso.hom =
            (Φ.hom.as.app W).toNatTrans.app k.fst ≫ (p0.app W).toFunctor.map k.iso.hom ≫
              (θ.hom.as.app W).toNatTrans.app k.snd :=
          coneLift_iso_hom Φ θ W k
        have hCohComp : (((eTrans.hom).app W).toFunctor.obj (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))).iso.hom ≫
              (v0.app W).toFunctor.map ((sndCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) =
            ((d0 ≫ p0).app W).toFunctor.map ((fstCompat.hom.as.app W).toNatTrans.app (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))) ≫
              (Φ.inv.as.app W).toNatTrans.app k.fst ≫ ((c.app W).toFunctor.obj k).iso.hom := twoFibreProductLeftEquiv_iso_hom_comp Φ θ eTrans fstCompat sndCompat hCoh W k
        change (((d0 ≫ p0).app W).toFunctor.map ((e1.hom.as.app W).toNatTrans.app k)) ≫ 𝟙 _ ≫
            ((spec.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((Rflat.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫
            ((v0.app W).toFunctor.map ((e2.hom.as.app W).toNatTrans.app k))
        rw [he1, he2, hspec]
        rw [show ((Rflat.app W).toFunctor.obj k).iso.hom =
            (((eTrans.hom).app W).toFunctor.obj (((PRPF).app W).toFunctor.obj (((r).app W).toFunctor.obj k))).iso.hom from rfl]
        erw [CategoryTheory.Functor.map_comp]
        have hlC : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} a0 v0
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone).hom.as.app W).toNatTrans.app k = 𝟙 _ := rfl
        rw [hlC]
        erw [CategoryTheory.Functor.map_id]
        repeat' erw [CategoryTheory.Category.comp_id]
        repeat' erw [CategoryTheory.Category.id_comp]
        erw [hCohComp, heCone]
        have hΦ : (Φ.inv.as.app W).toNatTrans.app k.fst ≫ (Φ.hom.as.app W).toNatTrans.app k.fst ≫
            ((p0.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd) =
            (p0.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd := by
          have hh := congrArg (fun m => (m.as.app W).toNatTrans.app k.fst) Φ.inv_hom_id
          simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Cat.Hom₂.comp_app] at hh
          exact (CategoryTheory.Category.assoc _ _ _).symm.trans (by
            rw [hh]
            erw [CategoryTheory.Category.id_comp]
            rfl)
        erw [hΦ]
        rfl)
  have hRflat : IsRepresentableWith (HoldsViaSome @Etale) Rflat :=
    isRepresentableWith_of_iso isoRflat.symm hspec
  exact ⟨eTrans, hRflat⟩

@[blueprint "cech_level_flatten_nested_lift_rep_etale"]
theorem cechLevel_flattenNestedLift_repEtale {D0 X0 S0 T0 U0 V0 : SchPseudofunctor.{u}}
    {d0 : D0 ⟶ X0} {tX0 : U0 ⟶ X0} {f0 : D0 ⟶ S0} {a0 : S0 ⟶ T0}
    {p0 : X0 ⟶ T0} {b0 : U0 ⟶ V0} {v0 : V0 ⟶ T0}
    (Φ : f0 ≫ a0 ≅ d0 ≫ p0) (θ : tX0 ≫ p0 ≅ b0 ≫ v0)
    (hbc : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d0 ≫ p0) v0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
        ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
                (Bicategory.associator _ _ _).symm)))
    (hD0 : IsGroupoidValued D0) (hS0 : IsGroupoidValued S0) (hV0 : IsGroupoidValued V0) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
          (Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
            (Bicategory.associator _ _ _).symm))
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0)
          (Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
            (Bicategory.associator _ _ _).symm)).symm) := by
  let eCone : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0) ≫ a0 ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) ≫ v0 :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) Φ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d0 tX0) p0 ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0) θ ≪≫
      (Bicategory.associator _ _ _).symm
  let c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 v0 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a0 v0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d0 tX0 ≫ b0) eCone
  let eR : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0 ≫ f0 ≅
      c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0 :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} a0 v0 _ _ eCone).symm
  let r : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f0
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d0 tX0) c eR
  let PRPF : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0 :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a0 v0 f0
  obtain ⟨eTrans, hRflat⟩ := flattenNestedLift_aux Φ θ hbc
  let Rflat : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d0 tX0) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0 :=
    r ≫ PRPF ≫ eTrans.hom
  have hRflat' : IsRepresentableWith (HoldsViaSome @Etale) Rflat := hRflat
  have hgOuter : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a0 v0)) := by
    intro W
    haveI := hD0 W
    haveI : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 v0) := by
      intro W2
      haveI := hS0 W2
      haveI := hV0 W2
      infer_instance
    haveI := this W
    infer_instance
  have hgFlat : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f0 ≫ a0) v0) := by
    intro W
    haveI := hD0 W
    haveI := hV0 W
    infer_instance
  have hgT2 : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d0 ≫ p0) v0) := by
    intro W
    haveI := hD0 W
    haveI := hV0 W
    infer_instance
  have heTinv : IsRepresentableWith (HoldsViaSome @Etale) eTrans.inv := by
    have h := equivalenceHom_reprEtale eTrans.symm hgT2 hgFlat
    exact h
  haveI : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((PRPF).app W).toFunctor).IsEquivalence :=
    fun W => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app a0 v0 f0 W
  have hPRPFinv : IsRepresentableWith (HoldsViaSome @Etale)
      PRPF.equivalenceOfIsEquivalence.inv := by
    have h := equivalenceHom_reprEtale PRPF.equivalenceOfIsEquivalence.symm hgFlat hgOuter
    exact h
  have hcomp : IsRepresentableWith (HoldsViaSome @Etale)
      (((r.vcomp (PRPF.vcomp eTrans.hom)).vcomp eTrans.inv).vcomp
        PRPF.equivalenceOfIsEquivalence.inv) :=
    compositionRepresentableEtale _ _
      (compositionRepresentableEtale _ _ hRflat heTinv) hPRPFinv
  exact repEtale_of_comp_equiv_inv' (CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom PRPF) rfl hcomp

end HodgeAtoms.Stack

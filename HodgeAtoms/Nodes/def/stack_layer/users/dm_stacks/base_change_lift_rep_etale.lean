module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The induced map `U ×_V V' ⟶ X ×_S V'` from a chart `ach` over `V` and `π' : V' ⟶ V`. -/
def liftM {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v) _ _
    ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π')
        (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
      Bicategory.whiskerLeftIso _
        ((α_ _ _ _) ≪≫
          Bicategory.whiskerLeftIso _
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
      Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg v) ≪≫
      (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v ≪≫
      (α_ _ _ _))

def liftMCellSeg1 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v))) ≫ f) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ ((ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) ≫ f)) :=
  (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) f)

theorem liftMCellSeg1_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg1 π' ach hg).hom = ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) f)).hom :=
  by simp only [liftMCellSeg1]

def liftMCellSeg2 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ ((ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) ≫ f)) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (ach ≫ ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) ≫ v))) :=
  Bicategory.whiskerLeftIso _ ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v))

theorem liftMCellSeg2_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg2 π' ach hg).hom = (Bicategory.whiskerLeftIso _ ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v))).hom :=
  by simp only [liftMCellSeg2]

def liftMCellSeg3 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (ach ≫ ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) ≫ v))) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ ((ach ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)) ≫ v)) :=
  Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (α_ ach (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).symm

theorem liftMCellSeg3_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg3 π' ach hg).hom = (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (α_ ach (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).symm).hom :=
  by simp only [liftMCellSeg3]

def liftMCellSeg4 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ ((ach ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)) ≫ v)) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (g ≫ v)) :=
  Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (Bicategory.whiskerRightIso hg v)

def liftMCellSeg5 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (g ≫ v)) (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ g) ≫ v) :=
  (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') g v).symm

theorem liftMCellSeg5_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg5 π' ach hg).hom = ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') g v).symm).hom :=
  by simp only [liftMCellSeg5]

def liftMCellSeg6 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ g) ≫ v) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') ≫ π') ≫ v) :=
  Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v

theorem liftMCellSeg6_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg6 π' ach hg).hom = (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v).hom :=
  by simp only [liftMCellSeg6]

def liftMCellSeg7 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') ≫ π') ≫ v) ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') ≫ (π'.vcomp v)) :=
  (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') π' v)

theorem liftMCellSeg7_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftMCellSeg7 π' ach hg).hom = ((α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') π' v)).hom :=
  by simp only [liftMCellSeg7]

def liftMCell {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')) (G := S))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v))) ≫ f) ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') ≫ (π'.vcomp v)) :=
  liftMCellSeg1 π' ach hg ≪≫ liftMCellSeg2 π' ach hg ≪≫
    liftMCellSeg3 π' ach hg ≪≫ liftMCellSeg4 π' ach hg ≪≫
    liftMCellSeg5 π' ach hg ≪≫ liftMCellSeg6 π' ach hg ≪≫
    liftMCellSeg7 π' ach hg

theorem liftM_eq_liftCell {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    liftM π' ach hg = TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v)
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ≫ (ach ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v))) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') (liftMCell π' ach hg) := by
  simp only [liftM, liftMCell, liftMCellSeg1, liftMCellSeg2, liftMCellSeg3,
    liftMCellSeg4, liftMCellSeg5, liftMCellSeg6, liftMCellSeg7]

/-- The induced map `X ×_S V' ⟶ X ×_S V` from `π' : V' ⟶ V`. -/
private def liftP {X S V V' : SchPseudofunctor.{u}}
    (f : X.StrongTrans S) (v : V.StrongTrans S) (π' : V'.StrongTrans V) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v _ _
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v) ≪≫ (α_ _ _ _).symm)

/-- The first component of the comparison `liftM ≫ liftP ≅ fst ≫ ach`. -/
private def ePhiFst {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftM π' ach hg ≫ liftP f v π') ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v ≅
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v :=
  (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f v _ _ _) ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v) _ _ _ ≪≫
    (α_ _ _ _).symm

/-- The second component of the comparison `liftM ≫ liftP ≅ fst ≫ ach`. -/
private def ePhiSnd {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (liftM π' ach hg ≫ liftP f v π') ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v :=
  (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v) _ _ _) π' ≪≫
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π').symm ≪≫
    Bicategory.whiskerLeftIso _ hg.symm ≪≫
    (α_ _ _ _).symm

/-- The components of `liftCompFst` are identities. -/
private theorem liftCompFst_hom_app.{c, v, a}
    {C : Type c} [Category.{v} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a, max c a}}
    (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
    (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    ((TauCeti.Stack.twoFiberProduct.liftCompFst α β c₁ d e).hom.as.app X).toNatTrans.app k =
      𝟙 _ :=
  rfl

/-- The components of `liftCompSnd` are identities. -/
private theorem liftCompSnd_hom_app.{c, v, a}
    {C : Type c} [Category.{v} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a, max c a}}
    (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
    (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    ((TauCeti.Stack.twoFiberProduct.liftCompSnd α β c₁ d e).hom.as.app X).toNatTrans.app k =
      𝟙 _ :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The components of `(ePhiFst).hom` are identities. -/
private theorem ePhiFst_hom_app {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    ((ePhiFst π' ach hg).hom.as.app b).toNatTrans.app k =
      𝟙 (((ach.app b).toFunctor.obj k.fst).fst) := by
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
    𝟙 (((ach.app b).toFunctor.obj k.fst).fst)
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The structure isomorphism of `liftP` at an object is the object's own. -/
private theorem liftP_obj_iso_hom {X S V V' : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} (π' : V'.StrongTrans V)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b) :
    (((liftP f v π').app b).toFunctor.obj y).iso.hom = y.iso.hom := by
  change (y.iso.hom ≫ 𝟙 _) = y.iso.hom
  simp only [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The structure isomorphism of `liftM` at an object. -/
private theorem liftM_obj_iso_hom {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    (((liftM π' ach hg).app b).toFunctor.obj k).iso.hom =
      ((ach.app b).toFunctor.obj k.fst).iso.hom ≫
        ((v.app b).toFunctor.map ((hg.hom.as.app b).toNatTrans.app k.fst ≫ k.iso.hom)) := by
  have hwl : ∀ {C D E : Cat.{u, u + 1}} (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) (X : C),
      (F ◁ η).toNatTrans.app X = η.toNatTrans.app (F.toFunctor.obj X) := by
    intro C D E F G H η X
    exact CategoryTheory.Cat.whiskerLeft_app F η X
  have hwr : ∀ {C D E : Cat.{u, u + 1}} {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E) (X : C),
      (η ▷ H).toNatTrans.app X = H.toFunctor.map (η.toNatTrans.app X) := by
    intro C D E F G η H X
    exact CategoryTheory.Cat.whiskerRight_app H η X
  simp only [liftM, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
    TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
    TauCeti.Stack.twoFiberProduct.liftIso_hom, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, Category.assoc, Category.id_comp,
    Category.comp_id, ← Functor.map_comp]
  repeat erw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  repeat erw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso]
  repeat erw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
  repeat erw [hwl, hwr, CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
  simp [← Functor.map_comp] <;> try rfl

/-- The components of `(ePhiSnd).hom` are `k.iso.inv` followed by the `hg` component. -/
private theorem ePhiSnd_hom_app2 {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    HEq (((ePhiSnd π' ach hg).hom.as.app b).toNatTrans.app k)
      (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) := by
  change HEq (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((π'.app b).toFunctor.map (𝟙 _)) ≫ k.iso.inv ≫
      (hg.inv.as.app b).toNatTrans.app k.fst ≫ 𝟙 _)
    (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst)
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  exact HEq.rfl

/-- The compatibility of the components of `ePhi` with the fibre-product cell,
in abstract bicategory form. -/
private theorem ePhiW {B : Type*} [Bicategory B] {P Q X S V V' U P2 : B}
    {m : P ⟶ P2} {p : P2 ⟶ Q} {F1 : P ⟶ U} {ach : U ⟶ Q} {sndP : P ⟶ V'} {g1 : U ⟶ V}
    {fstQ : Q ⟶ X} {sndQ : Q ⟶ V} {f : X ⟶ S} {v : V ⟶ S}
    {fstP2 : P2 ⟶ X} {sndP2 : P2 ⟶ V'} {π' : V' ⟶ V}
    {isoQ : fstQ ≫ f ≅ sndQ ≫ v} {isoP2 : fstP2 ≫ f ≅ sndP2 ≫ (π' ≫ v)}
    {isoP : F1 ≫ g1 ≅ sndP ≫ π'} {hg2 : ach ≫ sndQ ≅ g1}
    {liftCompFstP : p ≫ fstQ ≅ fstP2} {liftCompSndP : p ≫ sndQ ≅ sndP2 ≫ π'}
    {liftCompFstM : m ≫ fstP2 ≅ F1 ≫ (ach ≫ fstQ)} {liftCompSndM : m ≫ sndP2 ≅ sndP}
    (hm : m ◁ isoP2.hom =
      (α_ m fstP2 f).inv ≫ liftCompFstM.hom ▷ f ≫
        ((α_ F1 (ach ≫ fstQ) f) ≪≫
          Bicategory.whiskerLeftIso F1
            ((α_ ach fstQ f) ≪≫ Bicategory.whiskerLeftIso ach isoQ) ≪≫
          Bicategory.whiskerLeftIso F1 (α_ ach sndQ v).symm ≪≫
          Bicategory.whiskerLeftIso F1 (Bicategory.whiskerRightIso hg2 v) ≪≫
          (α_ F1 g1 v).symm ≪≫ Bicategory.whiskerRightIso isoP v ≪≫
          (α_ sndP π' v)).hom ≫
        liftCompSndM.inv ▷ (π' ≫ v) ≫ (α_ m sndP2 (π' ≫ v)).hom)
    (hp : p ◁ isoQ.hom =
      (α_ p fstQ f).inv ≫ liftCompFstP.hom ▷ f ≫
        (isoP2 ≪≫ (α_ sndP2 π' v).symm).hom ≫ liftCompSndP.inv ▷ v ≫ (α_ p sndQ v).hom) :
    HEq (((α_ m p fstQ) ≪≫ Bicategory.whiskerLeftIso m liftCompFstP ≪≫ liftCompFstM ≪≫
          (α_ F1 ach fstQ).symm).hom ▷ f ≫ (α_ (F1 ≫ ach) fstQ f).hom ≫
        (F1 ≫ ach) ◁ isoQ.hom ≫ (α_ (F1 ≫ ach) sndQ v).inv)
      ((α_ (m ≫ p) fstQ f).hom ≫ (m ≫ p) ◁ isoQ.hom ≫ (α_ (m ≫ p) sndQ v).inv ≫
        ((α_ m p sndQ) ≪≫ Bicategory.whiskerLeftIso m liftCompSndP ≪≫
            (α_ m sndP2 π').symm ≪≫ Bicategory.whiskerRightIso liftCompSndM π' ≪≫
            isoP.symm ≪≫ Bicategory.whiskerLeftIso F1 hg2.symm ≪≫
            (α_ F1 ach sndQ).symm).hom ▷ v) := by
  apply heq_of_eq
  simp only [Bicategory.comp_whiskerLeft]
  rw [hp]
  simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  rw [hm]
  simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  bicategory
  simp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, Category.id_comp, Category.comp_id]
  simp

theorem liftMCell_hom_app {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    ((liftMCell π' ach hg).hom.as.app b).toNatTrans.app k =
      ((ach.app b).toFunctor.obj k.fst).iso.hom ≫
        (v.app b).toFunctor.map ((hg.hom.as.app b).toNatTrans.app k.fst ≫ k.iso.hom) := by
  have h2 : ((liftMCell π' ach hg).hom.as.app b).toNatTrans.app k =
      (((liftM π' ach hg).app b).toFunctor.obj k).iso.hom := by
    change ((liftMCell π' ach hg).hom.as.app b).toNatTrans.app k =
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v)
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π').vcomp
          (ach.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π')
        (liftMCell π' ach hg)).app b).toFunctor.obj k).iso.hom
    rfl
  rw [h2]
  exact liftM_obj_iso_hom π' ach hg b k

/-- The comparison `liftM ≫ liftP ≅ fst ≫ ach` of the two maps `U ×_V V' ⟶ X ×_S V`. -/
private def ePhi {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    liftM π' ach hg ≫ liftP f v π' ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach :=
  TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f v
    (ePhiFst π' ach hg) (ePhiSnd π' ach hg) (eq_of_heq (ePhiW
      (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f (π'.vcomp v)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π')
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π')
            (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
          Bicategory.whiskerLeftIso _
            ((α_ _ _ _) ≪≫
              Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
          Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg v) ≪≫
          (α_ _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v ≪≫
          (α_ _ _ _)))
      (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f v
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v) ≫ π')
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v) ≪≫ (α_ _ _ _).symm))))

/-- The comparison `U ×_V V' ⟶ (X ×_S V') ×_{X ×_S V} U` underlying `liftM`. -/
private def phiLift {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (liftP f v π') ach) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (liftP f v π') ach (liftM π' ach hg)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (ePhi π' ach hg)

/-- The second component of `phiLift` on morphisms is the first component. -/
private theorem phiLift_map_snd {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k') :
    (((phiLift π' ach hg).app b).toFunctor.map φ).snd = φ.fst :=
  rfl

/-- The second component of the first component of `phiLift` on morphisms is the
second component. -/
private theorem phiLift_map_fst_snd {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k') :
    (((phiLift π' ach hg).app b).toFunctor.map φ).fst.snd = φ.snd :=
  rfl

/-- The first component of the first component of `phiLift` on morphisms is the
first component of `ach` on the first component. -/
private theorem phiLift_map_fst_fst {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k') :
    (((phiLift π' ach hg).app b).toFunctor.map φ).fst.fst =
      ((ach.app b).toFunctor.map φ.fst).fst :=
  rfl

/-- The first component of `liftP` on morphisms is the first component. -/
private theorem liftP_map_fst {X S V V' : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} (π' : V'.StrongTrans V)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {z w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b} (φ : z ⟶ w) :
    (((liftP f v π').app b).toFunctor.map φ).fst = φ.fst :=
  rfl

/-- The second component of `liftP` on morphisms is `π'` on the second component. -/
private theorem liftP_map_snd {X S V V' : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} (π' : V'.StrongTrans V)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {z w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b} (φ : z ⟶ w) :
    (((liftP f v π').app b).toFunctor.map φ).snd =
      (π'.app b).toFunctor.map φ.snd :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first component of the structure isomorphism of `phiLift` at an object is
the identity. -/
private theorem phiLift_obj_iso_hom_fst {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    (((phiLift π' ach hg).app b).toFunctor.obj k).iso.hom.fst =
      𝟙 (((ach.app b).toFunctor.obj k.fst).fst) :=
  ePhiFst_hom_app π' ach hg b k

/-- The second component of the structure isomorphism of `phiLift` at an object
is `k.iso.inv` followed by the `hg` component, up to heterogeneous equality of
the morphism types. -/
private theorem phiLift_obj_iso_hom_snd {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b) :
    HEq (((phiLift π' ach hg).app b).toFunctor.obj k).iso.hom.snd
      (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) :=
  ePhiSnd_hom_app2 π' ach hg b k

/-- `phiLift` is faithful on every fibre: a morphism in `U ×_V V'` is recovered
from its two components, which are `(Φ.map φ).snd` and `(Φ.map φ).fst.snd`. -/
private theorem phiLift_app_faithful {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((phiLift π' ach hg).app b).toFunctor.Faithful := by
  refine ⟨?_⟩
  intro k k' φ₁ φ₂ h
  apply CategoricalPullback.hom_ext
  · have h2 := congrArg CategoricalPullback.Hom.snd h
    rw [phiLift_map_snd π' ach hg b, phiLift_map_snd π' ach hg b] at h2
    exact h2
  · have h2 := congrArg (fun θ => θ.fst.snd) h
    rw [phiLift_map_fst_snd π' ach hg b, phiLift_map_fst_snd π' ach hg b] at h2
    exact h2

set_option backward.isDefEq.respectTransparency false in
/-- `phiLift` is full on every fibre: from `σ : Φ k ⟶ Φ k'`, take `θ` with
components `σ.snd` and `σ.fst.snd`. -/
private theorem phiLift_app_full {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((phiLift π' ach hg).app b).toFunctor.Full := by
  have hgcomp_inv_hom : ∀ z : U.obj b,
      (hg.inv.as.app b).toNatTrans.app z ≫ (hg.hom.as.app b).toNatTrans.app z = 𝟙 _ := by
    intro z
    exact congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.inv_hom_id
  have hgcomp_inv_hom_assoc : ∀ (z : U.obj b) {W : V.obj b}
      (t : (g.app b).toFunctor.obj z ⟶ W),
      (hg.inv.as.app b).toNatTrans.app z ≫ ((hg.hom.as.app b).toNatTrans.app z ≫ t) = t := by
    intro z W t
    rw [← Category.assoc, hgcomp_inv_hom, Category.id_comp]
  refine ⟨?_⟩
  intro k k' σ
  refine ⟨{ fst := σ.snd
            snd := σ.fst.snd
            w := ?_ }, ?_⟩
  · show (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom =
      k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd
    have hnat : ((ach.app b).toFunctor.map σ.snd).snd ≫
          (hg.hom.as.app b).toNatTrans.app k'.fst =
        (hg.hom.as.app b).toNatTrans.app k.fst ≫ (g.app b).toFunctor.map σ.snd := by
      exact (hg.hom.as.app b).toNatTrans.naturality σ.snd
    have h2 : (π'.app b).toFunctor.map σ.fst.snd ≫
          (k'.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k'.fst) =
        (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) ≫
          ((ach.app b).toFunctor.map σ.snd).snd := by
      have h := congrArg CategoricalPullback.Hom.snd σ.w
      simp only [TauCeti.Stack.twoFiberProduct.comp_snd'] at h
      rw [liftP_map_snd π' b, eq_of_heq (phiLift_obj_iso_hom_snd π' ach hg b k'),
        eq_of_heq (phiLift_obj_iso_hom_snd π' ach hg b k)] at h
      exact h
    have h3 : (π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv =
        k.iso.inv ≫ (g.app b).toFunctor.map σ.snd := by
      calc (π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv
          = ((π'.app b).toFunctor.map σ.fst.snd ≫
              (k'.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k'.fst)) ≫
            (hg.hom.as.app b).toNatTrans.app k'.fst := by
            simp [Category.assoc, hgcomp_inv_hom]
        _ = ((k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) ≫
              ((ach.app b).toFunctor.map σ.snd).snd) ≫
            (hg.hom.as.app b).toNatTrans.app k'.fst := by rw [h2]
        _ = k.iso.inv ≫ (g.app b).toFunctor.map σ.snd := by
            simp [Category.assoc, hnat, hgcomp_inv_hom_assoc]
    have h5 : k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd =
        (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom := by
      calc k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd
          = k.iso.hom ≫ ((π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv) ≫
              k'.iso.hom := by simp [Category.assoc]
        _ = k.iso.hom ≫ (k.iso.inv ≫ (g.app b).toFunctor.map σ.snd) ≫
              k'.iso.hom := by rw [h3]
        _ = (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom := by
            simp [Category.assoc]
    exact h5.symm
  · have hwf : σ.fst.fst = ((ach.app b).toFunctor.map σ.snd).fst := by
      have h := congrArg CategoricalPullback.Hom.fst σ.w
      simp only [TauCeti.Stack.twoFiberProduct.comp_fst'] at h
      rw [liftP_map_fst π' b, phiLift_obj_iso_hom_fst π' ach hg b k',
        phiLift_obj_iso_hom_fst π' ach hg b k] at h
      erw [Category.comp_id, Category.id_comp] at h
      exact h
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · rw [phiLift_map_fst_fst π' ach hg b]; exact hwf.symm
      · rw [phiLift_map_fst_snd π' ach hg b]
    · rw [phiLift_map_snd π' ach hg b]

/-- The `hg` components compose to the identity (inverse followed by the
forward component). -/
private theorem hgcomp_inv_hom_app {X S V U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : U.obj b) :
    (hg.inv.as.app b).toNatTrans.app z ≫ (hg.hom.as.app b).toNatTrans.app z = 𝟙 _ :=
  congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.inv_hom_id

/-- The `hg` components compose to the identity (forward followed by the
inverse component). -/
private theorem hgcomp_hom_inv_app {X S V U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : U.obj b) :
    (hg.hom.as.app b).toNatTrans.app z ≫ (hg.inv.as.app b).toNatTrans.app z = 𝟙 _ :=
  congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.hom_inv_id

/-- `phiLift` is essentially surjective on every fibre: the preimage of `y` is
`(y.snd, y.fst.snd)` with the iso `g y.snd ≅ π' y.fst.snd` from `hg` and `y.iso`. -/
private theorem phiLift_app_essSurj {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((phiLift π' ach hg).app b).toFunctor.EssSurj := by
  refine ⟨?_⟩
  intro y
  let e : (g.app b).toFunctor.obj y.snd ≅ (π'.app b).toFunctor.obj y.fst.snd :=
    { hom := (hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd
      inv := y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd
      hom_inv_id := by
        have h1 : y.iso.inv.snd ≫ y.iso.hom.snd = 𝟙 _ := by
          erw [← TauCeti.Stack.twoFiberProduct.comp_snd', Iso.inv_hom_id]
          simp only [TauCeti.Stack.twoFiberProduct.id_snd']
        have h1' : ∀ {W : V.obj b}
            (t : ((ach.app b).toFunctor.obj y.snd).snd ⟶ W),
            y.iso.inv.snd ≫ (y.iso.hom.snd ≫ t) = t := by
          intro W t
          simp only [← Category.assoc, h1, Category.id_comp]
        calc ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd) ≫
              (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd)
            = (hg.inv.as.app b).toNatTrans.app y.snd ≫
              (y.iso.inv.snd ≫ (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd)) :=
              Category.assoc _ _ _
          _ = (hg.inv.as.app b).toNatTrans.app y.snd ≫
              (hg.hom.as.app b).toNatTrans.app y.snd :=
              congrArg _ (h1' _)
          _ = 𝟙 _ := hgcomp_inv_hom_app ach hg b y.snd
      inv_hom_id := by
        have h2 : y.iso.hom.snd ≫ y.iso.inv.snd =
            𝟙 ((π'.app b).toFunctor.obj y.fst.snd) := by
          have h2' : y.iso.hom.snd ≫ y.iso.inv.snd =
              𝟙 (((liftP f v π').app b).toFunctor.obj y.fst).snd := by
            erw [← TauCeti.Stack.twoFiberProduct.comp_snd', Iso.hom_inv_id]
            simp only [TauCeti.Stack.twoFiberProduct.id_snd']
          exact h2'
        calc (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd) ≫
              ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd)
            = y.iso.hom.snd ≫ ((hg.hom.as.app b).toNatTrans.app y.snd ≫
              ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd)) :=
              Category.assoc _ _ _
          _ = y.iso.hom.snd ≫ y.iso.inv.snd := by
              congr 1
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ y.iso.inv.snd) (hgcomp_hom_inv_app ach hg b y.snd)).trans
                  (Category.id_comp _))
          _ = 𝟙 _ := h2 }
  let k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b :=
    ⟨y.snd, y.fst.snd, e⟩
  let e1a : (((liftM π' ach hg).app b).toFunctor.obj k).fst ≅ y.fst.fst :=
    { hom := y.iso.inv.fst
      inv := y.iso.hom.fst
      hom_inv_id := by
        have h1 : y.iso.inv.fst ≫ y.iso.hom.fst =
            𝟙 (((ach.app b).toFunctor.obj y.snd).fst) := by
          erw [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.inv_hom_id]
          simp only [TauCeti.Stack.twoFiberProduct.id_fst']
        exact h1
      inv_hom_id := by
        have h2 : y.iso.hom.fst ≫ y.iso.inv.fst = 𝟙 y.fst.fst := by
          have h2' : y.iso.hom.fst ≫ y.iso.inv.fst =
              𝟙 (((liftP f v π').app b).toFunctor.obj y.fst).fst := by
            erw [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.hom_inv_id]
            simp only [TauCeti.Stack.twoFiberProduct.id_fst']
          exact h2'
        exact h2 }
  have hcomp : (hg.hom.as.app b).toNatTrans.app k.fst ≫ k.iso.hom = y.iso.inv.snd := by
    show (hg.hom.as.app b).toNatTrans.app y.snd ≫
      ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd) = y.iso.inv.snd
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ y.iso.inv.snd) (hgcomp_hom_inv_app ach hg b y.snd)).trans
        (Category.id_comp _))
  have w1 : (f.app b).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom =
      (((liftM π' ach hg).app b).toFunctor.obj k).iso.hom ≫
        ((π'.vcomp v).app b).toFunctor.map (𝟙 y.fst.snd) := by
    rw [liftM_obj_iso_hom π' ach hg b k]
    erw [hcomp]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← liftP_obj_iso_hom π' b y.fst]
    exact y.iso.inv.w
  let e1 : (((phiLift π' ach hg).app b).toFunctor.obj k).fst ≅ y.fst :=
    CategoricalPullback.mkIso e1a (Iso.refl _) w1
  have wout : ((liftP f v π').app b).toFunctor.map e1.hom ≫ y.iso.hom =
      (((phiLift π' ach hg).app b).toFunctor.obj k).iso.hom ≫
        (ach.app b).toFunctor.map (𝟙 y.snd) := by
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    apply CategoricalPullback.hom_ext
    · rw [TauCeti.Stack.twoFiberProduct.comp_fst', liftP_map_fst π' b,
        phiLift_obj_iso_hom_fst π' ach hg b k]
      show y.iso.inv.fst ≫ y.iso.hom.fst = 𝟙 _
      simp only [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.inv_hom_id,
        TauCeti.Stack.twoFiberProduct.id_fst']
    · rw [TauCeti.Stack.twoFiberProduct.comp_snd', liftP_map_snd π' b,
        eq_of_heq (phiLift_obj_iso_hom_snd π' ach hg b k)]
      show (π'.app b).toFunctor.map (𝟙 y.fst.snd) ≫ y.iso.hom.snd =
        (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd) ≫
          (hg.inv.as.app b).toNatTrans.app y.snd
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        hgcomp_hom_inv_app ach hg b, Category.comp_id]
  exact ⟨k, ⟨CategoricalPullback.mkIso e1 (Iso.refl _) wout⟩⟩

/-- The comparison `phiLift` is an equivalence on every fibre. -/
private theorem phiLift_app_isEquivalence {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((phiLift π' ach hg).app b).toFunctor.IsEquivalence :=
  ⟨phiLift_app_faithful π' ach hg b, phiLift_app_full π' ach hg b,
    phiLift_app_essSurj π' ach hg b⟩

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representable étale chart along a map of the second factor:
the induced map of 2-fibre products is representable étale, with the expected
projections. -/
@[blueprint "def.stack_layer.users.dm_stacks.base_change_lift_rep_etale"]
theorem repEtale_twoFiberProduct_lift {X S V V' U : SchPseudofunctor.{u}}
    {f : X.StrongTrans S} {v : V.StrongTrans S} {g : U.StrongTrans V}
    (π' : V'.StrongTrans V) (ach : U.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v))
    (hach : IsRepresentableWith (HoldsViaSome @Etale) ach)
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (hX : IsGroupoidValued X) (hV' : IsGroupoidValued V') :
    ∃ m : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)),
      m = liftM π' ach hg ∧
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) ∧
      Nonempty (m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') := by
  let m : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)) :=
    liftM π' ach hg
  let p : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v) :=
    liftP f v π'
  let φ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p ach) :=
    phiLift π' ach hg
  have hP2 : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)) := by
    intro T
    haveI := hX T
    haveI := hV' T
    infer_instance
  have hRepFst : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ach) :=
    isRepresentableEtale_twoFiberProduct_fst hach hP2 p
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app b).toFunctor.IsEquivalence :=
    phiLift_app_isEquivalence π' ach hg
  have hRepComp : IsRepresentableWith (HoldsViaSome @Etale) (φ.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ach)) := by
    have h := hRepFst.comp_equivalence φ.equivalenceOfIsEquivalence
    rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  have hRepM : IsRepresentableWith (HoldsViaSome @Etale) m :=
    isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p ach m
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (ePhi π' ach hg)) hRepComp
  exact ⟨m, rfl, hRepM,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v) _ _ _⟩,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v) _ _ _⟩⟩

end HodgeAtoms.Stack

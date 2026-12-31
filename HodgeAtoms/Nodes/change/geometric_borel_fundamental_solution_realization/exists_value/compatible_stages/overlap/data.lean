module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u v₁ u₁ v₂ w

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- A scheme chart of the overlap of two stable pairs: a scheme with maps to the two quotients
and an equivalence from the 2-fibre product of the two classifying maps, compatible with the
two projections. -/
@[blueprint "stable_pair_overlap"]
structure StablePairOverlap {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d) where
  /-- The scheme underlying the overlap. -/
  W : Over S
  /-- The map to the quotient of the first pair. -/
  fst : W ⟶ a.pair.quotient
  /-- The map to the quotient of the second pair. -/
  snd : W ⟶ c.pair.quotient
  /-- The comparison with the 2-fibre product of the classifying maps. -/
  chart : StackOver.Hom (StackOver.twoFibreProduct a.classifying c.classifying) (Rep W)
  chart_equiv : ∀ V, ((chart.left.app V).toFunctor).IsEquivalence
  chart_fst : chart.left.vcomp (schemeStackMap fst.left) =
    (StackOver.twoFibreProductFst a.classifying c.classifying).left
  chart_snd : chart.left.vcomp (schemeStackMap snd.left) =
    (StackOver.twoFibreProductSnd a.classifying c.classifying).left

/-- The cell over a common base identifying, on the 2-fibre product of `Q ×_D A` and `Q ×_D C` over
`Q`, the two maps to `D` through `A` and through `C`. -/
@[blueprint "overlap_base_cell"]
def overlapBaseCell {X : Type u₁} [Category.{v₁} X] {D Q A C : LocallyDiscrete Xᵒᵖ ⥤ᵖ Cat.{v₂, max v₂ w}}
    (q : Q ⟶ D) (a : A ⟶ D) (c : C ⟶ D) :
    let p := TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q a
    let r := TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q c
    (TauCeti.Stack.twoFiberProduct.fst.{w, v₂} p r ≫ TauCeti.Stack.twoFiberProduct.snd.{w, v₂} q a) ≫ a ≅
      (TauCeti.Stack.twoFiberProduct.snd.{w, v₂} p r ≫ TauCeti.Stack.twoFiberProduct.snd.{w, v₂} q c) ≫ c :=
  let p := TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q a
  let r := TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q c
  let f := TauCeti.Stack.twoFiberProduct.fst.{w, v₂} p r
  let g := TauCeti.Stack.twoFiberProduct.snd.{w, v₂} p r
  α_ f _ a ≪≫ Bicategory.whiskerLeftIso f (TauCeti.Stack.twoFiberProduct.iso q a).symm ≪≫
    (α_ f p q).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso p r) q ≪≫
    α_ g r q ≪≫ Bicategory.whiskerLeftIso g (TauCeti.Stack.twoFiberProduct.iso q c) ≪≫
    (α_ g _ c).symm

/-- The map from the common comparison space of two stable pairs over a stack on the classifying
stack to the overlap of the two pairs. It remembers the two base points and the identification of
the two torsors. -/
@[blueprint "stable_pair_common_to_overlap"]
def EdidinGrahamStablePair.commonToOverlap {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a c : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver.Hom (a.common c q) (StackOver.twoFibreProduct a.classifying c.classifying) :=
  let pA := StackOver.twoFibreProductSnd q a.classifying
  let pC := StackOver.twoFibreProductSnd q c.classifying
  let f : StackOver.Hom (a.common c q)
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))) :=
    StackOver.Hom.mk' ((a.commonFst c q).left.vcomp pA.left)
      fun U x => (pA.str_app U _).trans ((a.commonFst c q).str_app U x)
  let g : StackOver.Hom (a.common c q)
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map c.pair.quotient.hom))) :=
    StackOver.Hom.mk' ((a.commonSnd c q).left.vcomp pC.left)
      fun U x => (pC.str_app U _).trans ((a.commonSnd c q).str_app U x)
  (StackOver.twoFibreProductLiftWithCells a.classifying c.classifying f g
    (overlapBaseCell.{u, u + 1, u, u + 1} q.left a.classifying.left c.classifying.left)).1

/-- The map to the overlap is the lift of the two base maps with the canonical cell. -/
theorem EdidinGrahamStablePair.commonToOverlap_left {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a c : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    (a.commonToOverlap c q).left =
      twoFibreProductLift.{u, u + 1} a.classifying.left c.classifying.left
        ((a.commonFst c q).left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left)
        ((a.commonSnd c q).left.vcomp (StackOver.twoFibreProductSnd q c.classifying).left)
        (overlapBaseCell.{u, u + 1, u, u + 1} q.left a.classifying.left c.classifying.left) :=
  StackOver.twoFibreProductLiftWithCells_left ..

end HodgeAtoms.Stack

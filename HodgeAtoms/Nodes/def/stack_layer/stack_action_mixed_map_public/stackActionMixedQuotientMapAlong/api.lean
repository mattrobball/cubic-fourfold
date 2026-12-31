module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The lift defining the base change of a morphism over `Z` forms a 2-Cartesian square. -/
private theorem twoFibreProductBaseChange_isTwoCartesian {S : Scheme.{u}} {X Y Z B : StackOver S}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom B Z)
    (u : StackOver.Hom X Y)
    (θf : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) :
    IsTwoCartesian (StackOver.twoFibreProductBaseChange qX qY c u θf).left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX.left c.left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY.left c.left) u.left := by
  let qXL : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qX.left
  let cL : B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := c.left
  let uL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := u.left
  let π : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL cL
  let g : StackOver.Hom (StackOver.twoFibreProduct qX c) Y :=
    StackOver.Hom.mk' (π ≫ uL) (fun V x => u.str_app V ((π.app ⟨Opposite.op V⟩).toFunctor.obj x))
  let E := StackOver.twoFibreProductLiftWithCells qY c g (StackOver.twoFibreProductSnd qX c)
    ((α_ π uL qY.left) ≪≫ Bicategory.whiskerLeftIso π θf ≪≫
      twoFibreProductComm.{u, u + 1} qXL cL)
  exact twoFibreProduct_changeOfFirstFactor_isTwoCartesian qX.left qY.left c.left u.left θf
    E.1.left E.2.1 E.2.2 (StackOver.twoFibreProductLiftWithCells_comm qY c g _ _)

/-- The mixed map along `c : C ⟶ BG` is the base change of the map of action quotients. -/
@[blueprint "stack_action_mixed_map_along_is_two_cartesian"]
theorem stackActionMixedQuotientMapAlong_isTwoCartesian {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    IsTwoCartesian (stackActionMixedQuotientMapAlong G X A c Y D f).left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left c.left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left c.left)
      (stackActionQuotientMap G X Y A D f).left := by
  have h : ∃ θf, stackActionMixedQuotientMapAlong G X A c Y D f =
      StackOver.twoFibreProductBaseChange (stackActionQuotientForget G X A)
        (stackActionQuotientForget G Y D) c (stackActionQuotientMap G X Y A D f) θf :=
    ⟨_, rfl⟩
  obtain ⟨θf, h⟩ := h
  rw [h]
  exact twoFibreProductBaseChange_isTwoCartesian _ _ _ _ _

/-- The mixed map along `c : C ⟶ BG` lies over `C`. -/
theorem stackActionMixedQuotientMapAlong_snd {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ e : Pseudofunctor.StrongTrans.Modification
        ((stackActionMixedQuotientMapAlong G X A c Y D f).left.vcomp
          (StackOver.twoFibreProductSnd (stackActionQuotientForget G Y D) c).left)
        (StackOver.twoFibreProductSnd (stackActionQuotientForget G X A) c).left,
      ∀ U, IsIso (e.app U) := by
  have h : ∃ θf, stackActionMixedQuotientMapAlong G X A c Y D f =
      StackOver.twoFibreProductBaseChange (stackActionQuotientForget G X A)
        (stackActionQuotientForget G Y D) c (stackActionQuotientMap G X Y A D f) θf :=
    ⟨_, rfl⟩
  obtain ⟨θf, h⟩ := h
  rw [h]
  exact (StackOver.twoFibreProductBaseChange_isTwoCartesian _ _ _ _ _).2

end HodgeAtoms.Stack

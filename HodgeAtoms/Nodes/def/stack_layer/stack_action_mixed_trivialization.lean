module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

/-- Two 2-Cartesian squares over the same pair of morphisms have equivalent apexes, compatibly with
the left and top edges. -/
theorem exists_apex_equivalence_both_edges {A A' B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {top' : StackInGroupoids.Hom A' B} {left' : StackInGroupoids.Hom A' C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) (h' : IsTwoCartesian top' left' right bottom) :
    ∃ e : StackInGroupoids.Hom A A',
      (∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) ∧
      (∃ i : Pseudofunctor.StrongTrans.Modification (e.vcomp left') left, ∀ U, IsIso (i.app U)) ∧
      ∃ j : Pseudofunctor.StrongTrans.Modification (e.vcomp top') top, ∀ U, IsIso (j.app U) := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  obtain ⟨cell', hcell'⟩ := h'.exists_lift_isEquivalence
  let T := TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom
  let p : T ⟶ C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} right bottom
  let l : A.toSchPseudofunctor ⟶ T :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell
  let l' : A'.toSchPseudofunctor ⟶ T :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top' left' cell'
  have hl' : ∀ U, (l'.app U).toFunctor.IsEquivalence := fun U => hcell' U.as
  let E := l'.equivalenceOfIsEquivalence
  let i : l ≫ p ≅ (left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor) :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} right bottom top left cell
  let i' : l' ≫ p ≅ (left' : A'.toSchPseudofunctor ⟶ C.toSchPseudofunctor) :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} right bottom top' left' cell'
  let θ : (l ≫ E.inv) ≫ (left' : A'.toSchPseudofunctor ⟶ C.toSchPseudofunctor) ≅ left :=
    Bicategory.whiskerLeftIso (l ≫ E.inv) i'.symm ≪≫
      Bicategory.associator l E.inv (l' ≫ p) ≪≫
      Bicategory.whiskerLeftIso l ((Bicategory.associator E.inv l' p).symm ≪≫
        Bicategory.whiskerRightIso E.counit p ≪≫ Bicategory.leftUnitor p) ≪≫ i
  let p₁ : T ⟶ B.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom
  let j : l ≫ p₁ ≅ (top : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom top left cell
  let j' : l' ≫ p₁ ≅ (top' : A'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom top' left' cell'
  let φ : (l ≫ E.inv) ≫ (top' : A'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ top :=
    Bicategory.whiskerLeftIso (l ≫ E.inv) j'.symm ≪≫
      Bicategory.associator l E.inv (l' ≫ p₁) ≪≫
      Bicategory.whiskerLeftIso l ((Bicategory.associator E.inv l' p₁).symm ≪≫
        Bicategory.whiskerRightIso E.counit p₁ ≪≫ Bicategory.leftUnitor p₁) ≪≫ j
  refine ⟨l ≫ E.inv, fun U => ?_, ⟨θ.hom.as, fun U => ⟨θ.inv.as.app U,
    congrArg (fun m => m.as.app U) θ.hom_inv_id, congrArg (fun m => m.as.app U) θ.inv_hom_id⟩⟩,
    φ.hom.as, fun U => ⟨φ.inv.as.app U,
    congrArg (fun m => m.as.app U) φ.hom_inv_id, congrArg (fun m => m.as.app U) φ.inv_hom_id⟩⟩
  have := hcell U
  have := hl' ⟨U⟩
  change ((l.app ⟨U⟩).toFunctor ⋙ (l'.app ⟨U⟩).toFunctor.inv).IsEquivalence
  have : (l.app ⟨U⟩).toFunctor.IsEquivalence := hcell U
  infer_instance

/-- The torsor trivializes the mixed quotient after base change to its total space, compatibly
with a chosen unit square `(k, t)` of the action quotient: the trivialization sends a point to
one whose image under `k` is its point of `[X/G]`. -/
theorem stackActionMixedQuotient_trivializes_of_unit {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (stackActionQuotient G X A).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hunit : IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
      (stackActionQuotientForget G X A).left t)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
    let BB := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))
    let bp : StackOver.Hom BP BB := StackOver.Hom.mk' (schemeStackMap P.π.left)
      (fun T x => by
        change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
          pt (yoneda.obj P.E.left) x ≫ P.E.hom
        rw [Category.assoc, P.π.w])
    let m := stackActionMixedQuotientToBase G X A B P
    let L := StackOver.twoFibreProduct m bp
    let R := StackInGroupoids.twoFiberProduct Y.toBase BP.toBase
    ∃ e : StackInGroupoids.Hom L.X R,
      (∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) ∧
      (∃ i : Pseudofunctor.StrongTrans.Modification
          (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Y.toBase BP.toBase))
          (StackOver.twoFibreProductSnd m bp).left,
        ∀ U, IsIso (i.app U)) ∧
      ∃ j : Pseudofunctor.StrongTrans.Modification
          (e.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y.toBase BP.toBase).vcomp k))
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m.left bp.left).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left
              (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)),
        ∀ U, IsIso (j.app U) := by
  intro Y BP BB bp m L R
  let q := (stackActionQuotientForget G X A).left
  let c := Classical.choose (torsor_classifyingMap_exists G.X B P)
  have hc := Classical.choose_spec (torsor_classifyingMap_exists G.X B P)
  obtain ⟨Λ⟩ := torsor_classifyingMap_total_iso G P c.left hc t ht
  have hm : m.left = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c.left :=
    congrArg (fun f => CategoryTheory.Over.Hom.left f) (stackActionMixedQuotientToBase_def G X A B P)
  have hE := (stackTwoFibreProductCartesianCell q c.left).1
  have hL := (stackTwoFibreProductCartesianCell m.left bp.left).1
  have hR := (stackTwoFibreProductCartesianCell Y.toBase BP.toBase).1
  have hL' := isTwoCartesian_paste_left (hm ▸ hE) hL rfl rfl
  have hR' := isTwoCartesian_paste_left hunit hR rfl rfl
  exact exists_apex_equivalence_both_edges (isTwoCartesian_of_iso_bottom Λ hL') hR'

/-- The torsor trivializes the mixed quotient after base change to its total space. -/
@[blueprint "stack_action_mixed_trivialization"]
theorem stackActionMixedQuotient_trivializes {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
    let BB := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))
    let bp : StackOver.Hom BP BB := StackOver.Hom.mk' (schemeStackMap P.π.left)
      (fun T x => by
        change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
          pt (yoneda.obj P.E.left) x ≫ P.E.hom
        rw [Category.assoc, P.π.w])
    let m := stackActionMixedQuotientToBase G X A B P
    let L := StackOver.twoFibreProduct m bp
    let R := StackInGroupoids.twoFiberProduct Y.toBase BP.toBase
    ∃ e : StackInGroupoids.Hom L.X R,
      (∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) ∧
      ∃ i : Pseudofunctor.StrongTrans.Modification
          (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Y.toBase BP.toBase))
          (StackOver.twoFibreProductSnd m bp).left,
        ∀ U, IsIso (i.app U) := by
  obtain ⟨k, t, hunit, ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
  obtain ⟨e, he, hi, -⟩ := stackActionMixedQuotient_trivializes_of_unit G X A B P k t hunit ht
  exact ⟨e, he, hi⟩

end HodgeAtoms.Stack

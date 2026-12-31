module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory
open Opposite TauCeti.AlgebraicGeometry.Spaces

open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

local instance {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Dimension transfer along a representable smooth morphism of pure relative
dimension `r`: if `Z` has dimension `m` at every geometric point, then `Y`
has dimension `m + r` at every geometric point. A step of
`smooth_artin_base_cone_grading`. -/
theorem smoothArtinDimensionTransfer {k : Type} [Field k]
    {Y Z : StackOver (Spec (CommRingCat.of k))}
    (f : StackInGroupoids.Hom Y.X Z.X)
    (hfsm : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (r : ℕ) (hpure : IsPureRelativeDimensionDMStacks f r)
    (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    {m : ℤ} (hZ : ∀ z : GeometricPoint Z.X, HasDimensionAt Z z m) :
    ∀ y : GeometricPoint Y.X, HasDimensionAt Y y (m + (r : ℤ)) := fun y =>
  hasDimensionAt_add_of_smooth_of_pureRelativeDimension f hfsm r hpure hover y (hZ _)

/-- Dimension transfer across an equivalence of stacks over a scheme: if `Z`
has dimension `d` at every geometric point, so does an equivalent stack `Y`. -/
theorem smoothArtinEquivDimensionTransfer {S : Scheme.{0}} {Y Z : StackOver S}
    (e : Bicategory.Equivalence Y.X.toSchPseudofunctor Z.X.toSchPseudofunctor)
    (hover : Nonempty (e.hom ≫ Z.toBase ≅ Y.toBase))
    {d : ℤ} (hZ : ∀ z : GeometricPoint Z.X, HasDimensionAt Z z d) :
    ∀ y : GeometricPoint Y.X, HasDimensionAt Y y d := by
  obtain ⟨hover⟩ := hover
  have hstr : ∀ (T : Scheme.{0}) (x : Z.X.toSchPseudofunctor.obj (.mk (op T))),
      Y.str ((e.inv.app (.mk (op T))).toFunctor.obj x) = Z.str x := by
    intro T x
    show pt (yoneda.obj S)
        ((Y.toBase.app (.mk (op T))).toFunctor.obj
          ((e.inv.app (.mk (op T))).toFunctor.obj x)) =
      pt (yoneda.obj S) ((Z.toBase.app (.mk (op T))).toFunctor.obj x)
    calc pt (yoneda.obj S)
          ((Y.toBase.app (.mk (op T))).toFunctor.obj
            ((e.inv.app (.mk (op T))).toFunctor.obj x))
        = pt (yoneda.obj S)
            (((e.hom ≫ Z.toBase).app (.mk (op T))).toFunctor.obj
              ((e.inv.app (.mk (op T))).toFunctor.obj x)) :=
          hom_eq _ ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp hover (.mk (op T)))).app _).inv
      _ = pt (yoneda.obj S)
            ((Z.toBase.app (.mk (op T))).toFunctor.obj
              ((e.hom.app (.mk (op T))).toFunctor.obj
                ((e.inv.app (.mk (op T))).toFunctor.obj x))) := rfl
      _ = pt (yoneda.obj S) ((Z.toBase.app (.mk (op T))).toFunctor.obj x) :=
          hom_eq _ (((Z.toBase.app (.mk (op T))).toFunctor.mapIso
            ((Cat.Hom.toNatIso
              (Pseudofunctor.StrongTrans.isoApp e.counit (.mk (op T)))).app x)).hom)
  let eOver : StackOver.Hom Z Y := StackOver.Hom.mk' e.inv hstr
  have he : eOver.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      (fun T => e.isEquivalence_inv_app _)
  exact hasDimensionAt_of_isFiberwiseEquiv eOver he hZ

/-- Dimension along a 2-Cartesian base change of a representable smooth
morphism of pure relative dimension `r`: if `C` (with structure morphism
`incl` followed by that of `E`) has dimension `m` at every geometric point,
then `Y` (with structure morphism `ι` followed by that of `V`) has dimension
`m + r` at every geometric point. -/
theorem smoothArtinBaseChangeHover {k : Type} [Field k]
    {Y C V E : StackOver (Spec (CommRingCat.of k))}
    (incl : C.X.toSchPseudofunctor ⟶ E.X.toSchPseudofunctor)
    (toE : V.X.toSchPseudofunctor ⟶ E.X.toSchPseudofunctor)
    (q : Y.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
    (ι : Y.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
    (cell : @Iso (Y.X.toSchPseudofunctor ⟶ E.X.toSchPseudofunctor)
      (Bicategory.homCategory Y.X.toSchPseudofunctor E.X.toSchPseudofunctor)
      (q ≫ incl)
      (ι ≫ toE))
    (htoE : @Iso (V.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
      (Bicategory.homCategory V.X.toSchPseudofunctor
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
      (toE ≫ (E.toBase : E.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)) V.toBase)
    (hcell : ∀ a, ((TauCeti.Stack.twoFiberProduct.lift incl toE q ι cell).app
      a).toFunctor.IsEquivalence) :
    Nonempty ((@Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
        (TauCeti.Stack.twoFiberProduct.lift incl toE q ι cell) hcell).hom ≫
      (⟨twoFibreProductStack incl toE,
        TauCeti.Stack.twoFiberProduct.fst incl toE ≫ incl ≫ E.toBase⟩ :
        StackOver (Spec (CommRingCat.of k))).toBase ≅
      (⟨Y.X, ι ≫ V.toBase⟩ :
        StackOver (Spec (CommRingCat.of k))).toBase) := by
  refine ⟨?_⟩
  rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom]
  exact @Iso.trans _ (Bicategory.homCategory _ _) _
    (ι ≫ (toE ≫ E.toBase))
    (ι ≫ V.toBase)
    ((α_ (TauCeti.Stack.twoFiberProduct.lift incl toE q ι cell)
        (TauCeti.Stack.twoFiberProduct.fst incl toE) (incl ≫ E.toBase)).symm ≪≫
      whiskerRightIso (TauCeti.Stack.twoFiberProduct.liftCompFst incl toE q ι cell)
        (incl ≫ E.toBase) ≪≫
      (α_ q incl E.toBase).symm ≪≫
      whiskerRightIso cell (E.toBase : E.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≪≫
      (α_ ι toE (E.toBase : E.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)))
    (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _
      Y.X.toSchPseudofunctor V.X.toSchPseudofunctor
      (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor ι
      (toE ≫ E.toBase) V.toBase htoE)

theorem smoothArtinBaseChangeDimension {k : Type} [Field k]
    {Y C V E : StackOver (Spec (CommRingCat.of k))}
    (incl : StackInGroupoids.Hom C.X E.X)
    (toE : StackInGroupoids.Hom V.X E.X)
    (q : StackInGroupoids.Hom Y.X C.X)
    (ι : StackInGroupoids.Hom Y.X V.X)
    (hcart : IsTwoCartesian q ι incl toE)
    (htoEover : Nonempty (toE.vcomp E.toBase ≅ V.toBase))
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) toE)
    (r : ℕ) (hpure : IsPureRelativeDimensionDMStacks toE r)
    {m : ℤ} (hC : ∀ c : GeometricPoint C.X,
      HasDimensionAt (⟨C.X, incl.vcomp E.toBase⟩ : StackOver (Spec (CommRingCat.of k))) c m) :
    ∀ y : GeometricPoint Y.X,
      HasDimensionAt (⟨Y.X, ι.vcomp V.toBase⟩ : StackOver (Spec (CommRingCat.of k))) y (m + (r : ℤ)) := by
  obtain ⟨cell, hcell⟩ := hcart.exists_lift_isEquivalence
  let liftQ := TauCeti.Stack.twoFiberProduct.lift incl toE q ι cell
  haveI : ∀ a, ((liftQ.app a).toFunctor).IsEquivalence := fun a => hcell a.as
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence liftQ
  obtain ⟨htoE⟩ := htoEover
  have hZ2 : ∀ z : GeometricPoint (twoFibreProductStack incl toE),
      HasDimensionAt
        (⟨twoFibreProductStack incl toE,
          TauCeti.Stack.twoFiberProduct.fst incl toE ≫ incl ≫ E.toBase⟩ :
          StackOver (Spec (CommRingCat.of k))) z (m + (r : ℤ)) :=
    smoothArtinDimensionTransfer
      (Y := ⟨twoFibreProductStack incl toE,
        TauCeti.Stack.twoFiberProduct.fst incl toE ≫ incl ≫ E.toBase⟩)
      (Z := ⟨C.X, incl.vcomp E.toBase⟩) (m := m)
      (show StackInGroupoids.Hom (twoFibreProductStack incl toE) C.X from
        TauCeti.Stack.twoFiberProduct.fst incl toE)
      (twoFibreProductFst_isRepresentableWith_smooth incl toE hsm) r
      (smoothArtinAtlasPureDimension incl toE r hpure) ⟨Iso.refl _⟩ hC
  refine smoothArtinEquivDimensionTransfer (Y := ⟨Y.X, ι.vcomp V.toBase⟩)
    (Z := ⟨twoFibreProductStack incl toE,
      TauCeti.Stack.twoFiberProduct.fst incl toE ≫ incl ≫ E.toBase⟩)
    (d := m + (r : ℤ)) e ?_ hZ2
  exact smoothArtinBaseChangeHover incl toE q ι cell htoE (fun a => hcell a.as)

end HodgeAtoms.Stack

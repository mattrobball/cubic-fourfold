module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.cartesian_fiber_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_transport_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- First third of `atlasZPartHChartJfCommDAux` (steps 1-6). -/
private noncomputable def atlasZPartHChartJfCommDAuxA {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcommIso : ((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left)))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left)).vcomp (T.W.inclusionOver Y').left) ((rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp (StackOver.twoFibreProductSnd p g).left) :=
  Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.StrongTrans.associator _ _ _)) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hqTcommIso)) ≪≫
    ((Pseudofunctor.StrongTrans.associator _ _ _).symm) ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.liftCompFst fZ aH rJf _ isoW) _) ≪≫
    ((Pseudofunctor.StrongTrans.associator _ _ _).symm)

/-- Middle third of `atlasZPartHChartJfCommDAux` (steps 7-11). -/
private noncomputable def atlasZPartHChartJfCommDAuxB {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hcommIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory ((rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp (StackOver.twoFibreProductSnd p g).left) (((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA))) :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellJf _) ≪≫
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.StrongTrans.associator _ _ _)) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hcommIso)) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.StrongTrans.associator _ _ _).symm)

/-- Last third of `atlasZPartHChartJfCommDAux` (steps 12-16). -/
private noncomputable def atlasZPartHChartJfCommDAuxC {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory (((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA))) ((((HodgeAtoms.schemeStackMap ιJf).vcomp (HodgeAtoms.schemeStackMap (f.fiberι a))).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA) :=
  ((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ιJf) ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)) rA).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberι a)) (HodgeAtoms.schemeStackMap f)).symm rA)
/-- Middle of `atlasZPartHChartJfCommDAux` (steps 13a-13). -/
private noncomputable def atlasZPartHChartJfCommDAuxCmid {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory ((((HodgeAtoms.schemeStackMap ιJf).vcomp (HodgeAtoms.schemeStackMap (f.fiberι a))).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA) ((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA)) :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberι a)) (HodgeAtoms.schemeStackMap f)) rA) ≪≫
    Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ιJf) ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)) rA
/-- Second part of the middle of `atlasZPartHChartJfCommDAux` (steps 13c-13d). -/
private noncomputable def atlasZPartHChartJfCommDAuxCmidB {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory ((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA)) ((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).vcomp (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a))).vcomp rA)) :=
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap ιJf) (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ((eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq (f.fiberι a) f).symm) ≪≫ (eqToIso (congrArg HodgeAtoms.schemeStackMap (Scheme.Hom.fiber_fac f a))) ≪≫ (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq (f.fiberToSpecResidueField a) (A.fromSpecResidueField a)))) rA))
/-- Four-fold reassociation of strong transformations, abstract form. -/
private def atlasZPartHChartJfAssoc4 {F G H I J : SchPseudofunctor.{u}}
    (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I) (δ : I ⟶ J) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F) (G := J))
      (α.vcomp ((β.vcomp γ).vcomp δ)) (((α.vcomp β).vcomp γ).vcomp δ) :=
  (Pseudofunctor.StrongTrans.associator α (β.vcomp γ) δ).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator α β γ).symm δ

/-- Last step of the middle of `atlasZPartHChartJfCommDAux` (step 13d), abstractly in
the four scheme maps and `rA`. -/
private noncomputable def atlasZPartHChartJfCommDAuxCmidC {U A C : Scheme.{u}} {a : A} {f : C ⟶ A}
    {ιJf : U ⟶ f.fiber a} {T : StackInGroupoids.{u}}
    (rA : StackInGroupoids.Hom (schemeStack A) T) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap ιJf).vcomp (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).vcomp (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a))).vcomp rA))
      ((((HodgeAtoms.schemeStackMap ιJf).vcomp (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))).vcomp (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a))).vcomp rA) :=
  atlasZPartHChartJfAssoc4 (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)) (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) rA



/-- Last part of `atlasZPartHChartJfCommDAux` (steps 14-16). -/
private noncomputable def atlasZPartHChartJfCommDAuxC2 {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcommIso : ((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left)))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory ((((HodgeAtoms.schemeStackMap ιJf).vcomp (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))).vcomp (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a))).vcomp rA) ((((HodgeAtoms.schemeStackMap ιJf).vcomp (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))).vcomp rT).vcomp (T.W.inclusionOver Y').left) :=
  Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hrTisoIso.symm) ≪≫
    ((Pseudofunctor.StrongTrans.associator _ _ _).symm)


/-- Auxiliary commutativity cell for `atlasZPartHChartJfRep`: the lift `ℓ` of `Jf` to
`Z ×_W H` composed with the `H`-chart pullback `fst_H ≫ qT` is isomorphic to
`ιJf ≫ fiberToSpec` followed by `rT`, by cancellation of the closed inclusion of `T`:
both sides composed with the inclusion agree via `hqTcommIso`, the square cell `cellJf`,
`hcommIso`, the fibre pullback condition, and `hrTisoIso`. Step of
`atlas_zpart_hchart_jf_rep`. -/
private noncomputable def atlasZPartHChartJfCommDIso {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcommIso : ((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left)))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA))
    (hcommIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
          (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).vcomp
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left))
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).vcomp rT) :=
  by
    refine iso_of_vcomp_inclusion_iso T.W ?_
    exact (atlasZPartHChartJfCommDAuxA p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT hqTcommIso rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩ ) ≪≫ (atlasZPartHChartJfCommDAuxB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ hcommIso ) ≪≫ (atlasZPartHChartJfCommDAuxC p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩ ) ≪≫ (atlasZPartHChartJfCommDAuxCmid p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩ ) ≪≫ (atlasZPartHChartJfCommDAuxCmidB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩ ) ≪≫ (atlasZPartHChartJfCommDAuxCmidC rA ) ≪≫ (atlasZPartHChartJfCommDAuxC2 p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT hqTcommIso rT rA hrTisoIso ⟨hcommIso⟩)


/-- The `Y'`-component of the coherence isomorphism `hcohI` of `hrCcoh`, as an
isomorphism `rC ≫ snd ≅ f ≫ rA`. Step of `atlas_zpart_hchart_jf_rep`. -/
private noncomputable def atlasZPartHChartJfCohSndIso {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (A : Scheme.{u}) (C : Scheme.{u}) (φ : A ⟶ U_V) (a : A) (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (hqisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (hρisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hrisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp (aV.vcomp (V.W.inclusionOver Y).left)))
    (sq : TwoCartesianSquareAt (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (hcohI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
        ((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.W.inclusionOver X).left))
        ((HodgeAtoms.schemeStackMap f).vcomp rA)
        ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
              (W.W.inclusionOver X).left).symm p.left) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
            (W.W.inclusionOver X).left p.left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
            (V.W.inclusionOver Y).left).symm ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ) hρisoI) q.left) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ)
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                    aH q.left)) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
            (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
            (V.W.inclusionOver Y).left) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f)
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
              (V.W.inclusionOver Y).left)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f) hrisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
            g.left).symm))) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA) :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcohI
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompSnd p.left g.left
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left))
      ((HodgeAtoms.schemeStackMap f).vcomp rA)
      ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
            (W.W.inclusionOver X).left).symm p.left) ≪≫
        (Pseudofunctor.StrongTrans.associator
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
          (W.W.inclusionOver X).left p.left) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
          (V.W.inclusionOver Y).left).symm ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                (HodgeAtoms.schemeStackMap ψ) hρisoI) q.left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                (HodgeAtoms.schemeStackMap ψ)
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                  aH q.left)) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
          (V.W.inclusionOver Y).left) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
          (V.W.inclusionOver Y).left) ≪≫
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
          ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (HodgeAtoms.schemeStackMap f)
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
            (V.W.inclusionOver Y).left)) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (HodgeAtoms.schemeStackMap f) hrisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
          g.left).symm))

/-- The `X`-component of the coherence isomorphism `hcohI` of `hrCcoh`, as an
isomorphism `rC ≫ fst ≅ ψ ≫ aW ≫ inclW`. Step of `atlas_zpart_hchart_jf_rep`. -/
private noncomputable def atlasZPartHChartJfCohFstIso {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (A : Scheme.{u}) (C : Scheme.{u}) (φ : A ⟶ U_V) (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (hqisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (hρisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hrisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp (aV.vcomp (V.W.inclusionOver Y).left)))
    (sq : TwoCartesianSquareAt (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (hcohI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
        ((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.W.inclusionOver X).left))
        ((HodgeAtoms.schemeStackMap f).vcomp rA)
        ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
              (W.W.inclusionOver X).left).symm p.left) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
            (W.W.inclusionOver X).left p.left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
            (V.W.inclusionOver Y).left).symm ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ) hρisoI) q.left) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ)
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                    aH q.left)) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
            (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
            (V.W.inclusionOver Y).left) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f)
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
              (V.W.inclusionOver Y).left)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f) hrisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
            g.left).symm))) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left)) :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcohI
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)) ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompFst p.left g.left
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left))
      ((HodgeAtoms.schemeStackMap f).vcomp rA)
      ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
            (W.W.inclusionOver X).left).symm p.left) ≪≫
        (Pseudofunctor.StrongTrans.associator
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
          (W.W.inclusionOver X).left p.left) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator
          ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
          (V.W.inclusionOver Y).left).symm ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                (HodgeAtoms.schemeStackMap ψ) hρisoI) q.left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                (HodgeAtoms.schemeStackMap ψ)
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                  aH q.left)) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
          (V.W.inclusionOver Y).left) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
          (V.W.inclusionOver Y).left) ≪≫
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
          ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (HodgeAtoms.schemeStackMap f)
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
            (V.W.inclusionOver Y).left)) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (HodgeAtoms.schemeStackMap f) hrisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
          g.left).symm))

/-- The `X`-level isomorphism `isoX` for `atlasZPartHChartJfRep`, from `hfZiso`,
`cellJf`, `hrCisoIso` and `hρisoIso`. Step of `atlas_zpart_hchart_jf_rep`. -/
private noncomputable def atlasZPartHChartJfIsoXComposite {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (fZ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (hfZiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.W.toStack.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.W.inclusionOver X).left)
      ((Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)))
    (hrCisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.W.inclusionOver X).left)))
    (hρisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      ((rJf.vcomp fZ).vcomp (W.W.inclusionOver X).left)
      (((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH).vcomp
        (W.W.inclusionOver X).left) :=
  (Pseudofunctor.StrongTrans.associator _ _ _) ≪≫
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rJf hfZiso) ≪≫
  ((Pseudofunctor.StrongTrans.associator _ _ _).symm) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellJf
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)) ≪≫
  (Pseudofunctor.StrongTrans.associator _ _ _) ≪≫
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.StrongTrans.associator _ _ _)) ≪≫
  ((Pseudofunctor.StrongTrans.associator _ _ _).symm) ≪≫
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hrCisoIso) ≪≫
  ((Pseudofunctor.StrongTrans.associator _ _ _).symm) ≪≫
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hρisoIso _)) ≪≫
  ((Pseudofunctor.StrongTrans.associator _ _ _).symm) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator _ _ _) _) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.StrongTrans.associator _ _ _).symm) _) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator _ _ _).symm _) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Pseudofunctor.StrongTrans.associator _ _ _) _) _)

/-- Abstract component evaluation of the 15-step `IsoX` chain of strong transformations.
Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfIsoXChain_app
    {FJ FZ FW FX FX' FF FC FU FH : SchPseudofunctor.{u}}
    (rJf : FJ ⟶ FZ) (fZ : FZ ⟶ FW) (inclW : FW ⟶ FX) (inclZ : FZ ⟶ FX') (fst : FX' ⟶ FX)
    (ιJf : FJ ⟶ FF) (fib : FF ⟶ FC) (rC : FC ⟶ FX') (ψ : FC ⟶ FU) (aW : FU ⟶ FW)
    (ρ : FU ⟶ FH) (aH : FH ⟶ FW)
    (cellJf : rJf ≫ inclZ ≅ ιJf ≫ (fib ≫ rC))
    (hfZiso : fZ ≫ inclW ≅ inclZ ≫ fst)
    (hrCisoIso : rC ≫ fst ≅ ψ ≫ (aW ≫ inclW))
    (hρisoIso : aW ≅ ρ ≫ aH)
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : FJ.obj t) :
    ((((Pseudofunctor.StrongTrans.associator rJf fZ inclW) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rJf hfZiso) ≪≫
      (Pseudofunctor.StrongTrans.associator rJf inclZ fst).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellJf fst) ≪≫
      (Pseudofunctor.StrongTrans.associator ιJf (fib ≫ rC) fst) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ιJf
        (Pseudofunctor.StrongTrans.associator fib rC fst)) ≪≫
      (Pseudofunctor.StrongTrans.associator ιJf fib (rC ≫ fst)).symm ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ιJf ≫ fib) hrCisoIso) ≪≫
      (Pseudofunctor.StrongTrans.associator (ιJf ≫ fib) ψ (aW ≫ inclW)).symm ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ((ιJf ≫ fib) ≫ ψ)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hρisoIso inclW)) ≪≫
      (Pseudofunctor.StrongTrans.associator ((ιJf ≫ fib) ≫ ψ) (ρ ≫ aH) inclW).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Pseudofunctor.StrongTrans.associator (ιJf ≫ fib) ψ (ρ ≫ aH)) inclW) ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ιJf ≫ fib)
          (Pseudofunctor.StrongTrans.associator ψ ρ aH).symm) inclW) ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Pseudofunctor.StrongTrans.associator (ιJf ≫ fib) (ψ ≫ ρ) aH).symm inclW) ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator ιJf fib (ψ ≫ ρ)) aH) inclW)).hom.as.app t).toNatTrans.app x) =
      (hfZiso.hom.as.app t).toNatTrans.app ((rJf.app t).toFunctor.obj x) ≫
        (fst.app t).toFunctor.map ((cellJf.hom.as.app t).toNatTrans.app x) ≫
        (hrCisoIso.hom.as.app t).toNatTrans.app ((fib.app t).toFunctor.obj ((ιJf.app t).toFunctor.obj x)) ≫
        (inclW.app t).toFunctor.map ((hρisoIso.hom.as.app t).toNatTrans.app
          ((ψ.app t).toFunctor.obj ((fib.app t).toFunctor.obj ((ιJf.app t).toFunctor.obj x)))) := by
  have st_comp : ∀ {F G : SchPseudofunctor.{u}} {α β γ : F ⟶ G}
      (m₁ : α ⟶ β) (m₂ : β ⟶ γ) (z : F.obj t),
      ((m₁ ≫ m₂).as.app t).toNatTrans.app z =
        (m₁.as.app t).toNatTrans.app z ≫ (m₂.as.app t).toNatTrans.app z :=
    fun _ _ _ => rfl
  have st_aH : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).hom.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).hom.toNatTrans.app z = _
    exact Cat.associator_hom_app _ _ _ _
  have st_aI : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).inv.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).inv.toNatTrans.app z = _
    exact Cat.associator_inv_app _ _ _ _
  have st_wL : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) {β γ : G ⟶ H}
      (m : β ⟶ γ) (z : F.obj t),
      (((Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) α m).as.app t).toNatTrans.app z) =
        (m.as.app t).toNatTrans.app ((α.app t).toFunctor.obj z) := by
    intro F G H α β γ m z
    change ((α.app t) ◁ (m.as.app t)).toNatTrans.app z = _
    exact Cat.whiskerLeft_app _ _ _
  have st_wR : ∀ {F G H : SchPseudofunctor.{u}} {α β : F ⟶ G}
      (m : α ⟶ β) (γ : G ⟶ H) (z : F.obj t),
      (((Bicategory.whiskerRight (B := SchPseudofunctor.{u}) m γ).as.app t).toNatTrans.app z) =
        (γ.app t).toFunctor.map ((m.as.app t).toNatTrans.app z) := by
    intro F G H α β m γ z
    change ((m.as.app t) ▷ (γ.app t)).toNatTrans.app z = _
    exact Cat.whiskerRight_app _ _ _
  have id_elim : ∀ {X0 X1 X2 X3 : FX.obj t} {H4 : FH.obj t}
      (f1 : X0 ⟶ X1) (f2 : X1 ⟶ X2) (f3 : X2 ⟶ X3)
      (f4 : X3 ⟶ (inclW.app t).toFunctor.obj ((aH.app t).toFunctor.obj H4)),
      𝟙 X0 ≫ f1 ≫ 𝟙 X1 ≫ f2 ≫ 𝟙 X2 ≫ 𝟙 X2 ≫ 𝟙 X2 ≫ f3 ≫ 𝟙 X3 ≫ f4 ≫
        𝟙 _ ≫ (inclW.app t).toFunctor.map (𝟙 ((aH.app t).toFunctor.obj H4)) ≫
        (inclW.app t).toFunctor.map (𝟙 ((aH.app t).toFunctor.obj H4)) ≫
        (inclW.app t).toFunctor.map (𝟙 ((aH.app t).toFunctor.obj H4)) ≫
        (inclW.app t).toFunctor.map ((aH.app t).toFunctor.map (𝟙 H4)) =
      f1 ≫ f2 ≫ f3 ≫ f4 := by
    intro _ _ _ _ _ _ _ _ _
    rw [(aH.app t).toFunctor.map_id, (inclW.app t).toFunctor.map_id]
    simp only [Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, st_comp, st_wL, st_wR, st_aH, st_aI]
  exact id_elim _ _ _ _

/-- Pointwise evaluation of `atlasZPartHChartJfIsoXComposite` at a test scheme and point.
Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfIsoXComponent {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (fZ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (hfZiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.W.toStack.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.W.inclusionOver X).left)
      ((Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)))
    (hrCisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.W.inclusionOver X).left)))
    (hρisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (schemeStack Jf).toSchPseudofunctor.obj t) :
    ((atlasZPartHChartJfIsoXComposite p g W A C a f rC U_W ψ H aH aW ρ Z fZ Jf ιJf rJf
        cellJf hfZiso hrCisoIso hρisoIso).hom.as.app t).toNatTrans.app x =
      (hfZiso.hom.as.app t).toNatTrans.app ((rJf.app t).toFunctor.obj x) ≫
        (((cellJf.hom.as.app t).toNatTrans.app x).fst) ≫
        (hrCisoIso.hom.as.app t).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) ≫
        ((W.W.inclusionOver X).left.app t).toFunctor.map
          ((hρisoIso.hom.as.app t).toNatTrans.app
            (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
                (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)))) :=
  atlasZPartHChartJfIsoXChain_app rJf fZ (W.W.inclusionOver X).left
    (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberι a)) rC
    (HodgeAtoms.schemeStackMap ψ) aW (HodgeAtoms.schemeStackMap ρ) aH
    cellJf hfZiso hrCisoIso hρisoIso t x

/-- Pointwise evaluation of the composite `atlasZPartHChartJfCommDAuxA ≪≫ ... ≪≫ C2` at a test
scheme and point. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfCommDComponent {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W) (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (T : IntegralClosedSubstack Y')
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcommIso : ((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left)))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (hrTisoIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA))
    (hcommIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (schemeStack Jf).toSchPseudofunctor.obj t)
    (hsch : ((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) =
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app t).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x))) :
    ((T.W.inclusionOver Y').left.app t).toFunctor.map
      (((atlasZPartHChartJfCommDIso p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
        cellJf isoW T qT hqTcommIso rT rA hrTisoIso hcommIso).hom.as.app t).toNatTrans.app x) =
      (hqTcommIso.hom.as.app t).toNatTrans.app ((rJf.app t).toFunctor.obj x) ≫
        (((cellJf.hom.as.app t).toNatTrans.app x).snd) ≫
        (hcommIso.hom.as.app t).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) ≫
        (rA.app t).toFunctor.map (eqToHom hsch) ≫
        (hrTisoIso.inv.as.app t).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) := by
  have h1 := iso_of_vcomp_inclusion_iso_map_app T.W
    ((atlasZPartHChartJfCommDAuxA p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT hqTcommIso rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩) ≪≫
      (atlasZPartHChartJfCommDAuxB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ hcommIso) ≪≫
      (atlasZPartHChartJfCommDAuxC p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩) ≪≫
      (atlasZPartHChartJfCommDAuxCmid p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩) ≪≫
      (atlasZPartHChartJfCommDAuxCmidB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩) ≪≫
      (atlasZPartHChartJfCommDAuxCmidC rA) ≪≫
      (atlasZPartHChartJfCommDAuxC2 p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf cellJf isoW T qT hqTcommIso rT rA hrTisoIso ⟨hcommIso⟩)) t x
  refine h1.trans ?_
  have st_comp : ∀ {F G : SchPseudofunctor.{u}} {α β γ : F ⟶ G}
      (m₁ : α ⟶ β) (m₂ : β ⟶ γ) (z : F.obj t),
      ((m₁ ≫ m₂).as.app t).toNatTrans.app z =
        (m₁.as.app t).toNatTrans.app z ≫ (m₂.as.app t).toNatTrans.app z :=
    fun _ _ _ => rfl
  have st_aH : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).hom.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).hom.toNatTrans.app z = _
    exact Cat.associator_hom_app _ _ _ _
  have st_aI : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).inv.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).inv.toNatTrans.app z = _
    exact Cat.associator_inv_app _ _ _ _
  have st_wL : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) {β γ : G ⟶ H}
      (m : β ⟶ γ) (z : F.obj t),
      (((Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) α m).as.app t).toNatTrans.app z) =
        (m.as.app t).toNatTrans.app ((α.app t).toFunctor.obj z) := by
    intro F G H α β γ m z
    change ((α.app t) ◁ (m.as.app t)).toNatTrans.app z = _
    exact Cat.whiskerLeft_app _ _ _
  have st_wR : ∀ {F G H : SchPseudofunctor.{u}} {α β : F ⟶ G}
      (m : α ⟶ β) (γ : G ⟶ H) (z : F.obj t),
      (((Bicategory.whiskerRight (B := SchPseudofunctor.{u}) m γ).as.app t).toNatTrans.app z) =
        (γ.app t).toFunctor.map ((m.as.app t).toNatTrans.app z) := by
    intro F G H α β m γ z
    change ((m.as.app t) ▷ (γ.app t)).toNatTrans.app z = _
    exact Cat.whiskerRight_app _ _ _
  have auxA : ∀ {FJ FZH FZ FT FX' FY' : SchPseudofunctor.{u}}
      (ℓ : FJ ⟶ FZH) (fstZH : FZH ⟶ FZ) (qT : FZ ⟶ FT) (inclT : FT ⟶ FY')
      (inclZ : FZ ⟶ FX') (sndX : FX' ⟶ FY') (rJf : FJ ⟶ FZ)
      (hqT : qT ≫ inclT ≅ inclZ ≫ sndX) (hliftFst : ℓ ≫ fstZH ≅ rJf) (z : FJ.obj t),
      (((Pseudofunctor.StrongTrans.associator ℓ (fstZH ≫ qT) inclT ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ℓ
            (Pseudofunctor.StrongTrans.associator fstZH qT inclT) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ℓ
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fstZH hqT) ≪≫
          (Pseudofunctor.StrongTrans.associator ℓ fstZH (inclZ ≫ sndX)).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hliftFst (inclZ ≫ sndX) ≪≫
          (Pseudofunctor.StrongTrans.associator rJf inclZ sndX).symm).hom.as.app t).toNatTrans.app z) =
        (hqT.hom.as.app t).toNatTrans.app ((fstZH.app t).toFunctor.obj ((ℓ.app t).toFunctor.obj z)) ≫
          (sndX.app t).toFunctor.map ((inclZ.app t).toFunctor.map ((hliftFst.hom.as.app t).toNatTrans.app z)) := by
    intro FJ FZH FZ FT FX' FY' ℓ fstZH qT inclT inclZ sndX rJf hqT hliftFst z
    have elim : ∀ {Y0 Y1 Y2 : FY'.obj t} (f1 : Y0 ⟶ Y1) (f2 : Y1 ⟶ Y2),
        𝟙 Y0 ≫ 𝟙 Y0 ≫ f1 ≫ 𝟙 Y1 ≫ f2 ≫ 𝟙 Y2 = f1 ≫ f2 := by
      intros; simp only [Category.id_comp, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, st_comp, st_wL, st_wR, st_aH, st_aI]
    exact elim _ _
  have auxB : ∀ {FJ FZ FX' FY' FF FC FA : SchPseudofunctor.{u}}
      (rJf : FJ ⟶ FZ) (inclZ : FZ ⟶ FX') (sndX : FX' ⟶ FY')
      (ιJf : FJ ⟶ FF) (fib : FF ⟶ FC) (rC : FC ⟶ FX') (f : FC ⟶ FA) (rA : FA ⟶ FY')
      (cellJf : rJf ≫ inclZ ≅ ιJf ≫ (fib ≫ rC)) (hcommIso : rC ≫ sndX ≅ f ≫ rA) (z : FJ.obj t),
      (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellJf sndX ≪≫
          Pseudofunctor.StrongTrans.associator ιJf (fib ≫ rC) sndX ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ιJf
            (Pseudofunctor.StrongTrans.associator fib rC sndX) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ιJf
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fib hcommIso) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ιJf
            (Pseudofunctor.StrongTrans.associator fib f rA).symm).hom.as.app t).toNatTrans.app z) =
        (sndX.app t).toFunctor.map ((cellJf.hom.as.app t).toNatTrans.app z) ≫
          (hcommIso.hom.as.app t).toNatTrans.app ((fib.app t).toFunctor.obj ((ιJf.app t).toFunctor.obj z)) := by
    intro FJ FZ FX' FY' FF FC FA rJf inclZ sndX ιJf fib rC f rA cellJf hcommIso z
    have elim : ∀ {Y0 Y1 Y2 : FY'.obj t} (f1 : Y0 ⟶ Y1) (f2 : Y1 ⟶ Y2),
        f1 ≫ 𝟙 Y1 ≫ 𝟙 Y1 ≫ f2 ≫ 𝟙 Y2 = f1 ≫ f2 := by
      intros; simp only [Category.id_comp, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, st_comp, st_wL, st_wR, st_aH, st_aI]
    exact elim _ _
  have auxAssoc4 : ∀ {F0 F1 F2 F3 F4 : SchPseudofunctor.{u}}
      (α : F0 ⟶ F1) (β : F1 ⟶ F2) (γ : F2 ⟶ F3) (δ : F3 ⟶ F4) (z : F0.obj t),
      ((((Pseudofunctor.StrongTrans.associator α (β ≫ γ) δ).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator α β γ).symm δ).hom.as.app t).toNatTrans.app z) =
        𝟙 ((δ.app t).toFunctor.obj ((γ.app t).toFunctor.obj ((β.app t).toFunctor.obj ((α.app t).toFunctor.obj z)))) := by
    intro F0 F1 F2 F3 F4 α β γ δ z
    have elim : ∀ {A : F3.obj t}, 𝟙 ((δ.app t).toFunctor.obj A) ≫ (δ.app t).toFunctor.map (𝟙 A) =
        𝟙 ((δ.app t).toFunctor.obj A) := by
      intro A; rw [(δ.app t).toFunctor.map_id, Category.id_comp]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      st_comp, st_wR, st_aI]
    exact elim
  have auxAssoc4Inv : ∀ {F0 F1 F2 F3 F4 : SchPseudofunctor.{u}}
      (α : F0 ⟶ F1) (β : F1 ⟶ F2) (γ : F2 ⟶ F3) (δ : F3 ⟶ F4) (z : F0.obj t),
      (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator α β γ) δ ≪≫
          Pseudofunctor.StrongTrans.associator α (β ≫ γ) δ).hom.as.app t).toNatTrans.app z) =
        𝟙 ((δ.app t).toFunctor.obj ((γ.app t).toFunctor.obj ((β.app t).toFunctor.obj ((α.app t).toFunctor.obj z)))) := by
    intro F0 F1 F2 F3 F4 α β γ δ z
    have elim : ∀ {A : F3.obj t}, (δ.app t).toFunctor.map (𝟙 A) ≫ 𝟙 ((δ.app t).toFunctor.obj A) =
        𝟙 ((δ.app t).toFunctor.obj A) := by
      intro A; rw [(δ.app t).toFunctor.map_id, Category.id_comp]
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, st_comp, st_wR, st_aH]
    exact elim
  have auxCmidB : ∀ {FJ FF FA FY' : SchPseudofunctor.{u}}
      (ιJf : FJ ⟶ FF) {m₁ m₂ : FF ⟶ FA} (e : m₁ ≅ m₂) (rA : FA ⟶ FY') (z : FJ.obj t),
      (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ιJf
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e rA)).hom.as.app t).toNatTrans.app z) =
        (rA.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app ((ιJf.app t).toFunctor.obj z)) := by
    intro _ _ _ _ _ _ _ _ _ _
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, st_wL, st_wR]
    rfl
  have auxC2 : ∀ {FJ FS FA FT FY' : SchPseudofunctor.{u}}
      (u : FJ ⟶ FS) (fromSpec : FS ⟶ FA) (rA : FA ⟶ FY') (rT : FS ⟶ FT) (inclT : FT ⟶ FY')
      (hrT : rT ≫ inclT ≅ fromSpec ≫ rA) (z : FJ.obj t),
      (((Pseudofunctor.StrongTrans.associator u fromSpec rA ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u hrT.symm ≪≫
          (Pseudofunctor.StrongTrans.associator u rT inclT).symm).hom.as.app t).toNatTrans.app z) =
        (hrT.inv.as.app t).toNatTrans.app ((u.app t).toFunctor.obj z) := by
    intro FJ FS FA FT FY' u fromSpec rA rT inclT hrT z
    have elim : ∀ {Y0 Y1 : FY'.obj t} (f : Y0 ⟶ Y1), 𝟙 Y0 ≫ f ≫ 𝟙 Y1 = f := by
      intros; simp only [Category.id_comp, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      st_comp, st_wL, st_aH, st_aI]
    exact elim _
  have hA : ((atlasZPartHChartJfCommDAuxA p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT hqTcommIso rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩).hom.as.app t).toNatTrans.app x =
      (hqTcommIso.hom.as.app t).toNatTrans.app ((rJf.app t).toFunctor.obj x) := by
    have hA0 := auxA
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
        (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH)
      qT.left (T.W.inclusionOver Y').left
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      (StackOver.twoFibreProductSnd p g).left rJf
      hqTcommIso (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} fZ aH rJf _ isoW) x
    have hlift_id :
        ((StackOver.twoFibreProductSnd p g).left.app t).toFunctor.map
          (((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.app t).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} fZ aH rJf _ isoW).hom.as.app t).toNatTrans.app x)) =
        𝟙 _ := by
      let inclZT : Z.1.W.toStack.toSchPseudofunctor.obj t ⥤
          (StackOver.twoFibreProduct p g).X.toSchPseudofunctor.obj t :=
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.app t).toFunctor
      let sndXT : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor.obj t ⥤
          Y'.X.toSchPseudofunctor.obj t :=
        ((StackOver.twoFibreProductSnd p g).left.app t).toFunctor
      change sndXT.map (inclZT.map (𝟙 ((rJf.app t).toFunctor.obj x))) = 𝟙 _
      rw [inclZT.map_id, sndXT.map_id]
    dsimp only [atlasZPartHChartJfCommDAuxA]
    exact hA0.trans ((congrArg ((hqTcommIso.hom.as.app t).toNatTrans.app ((rJf.app t).toFunctor.obj x) ≫ ·) hlift_id).trans (Category.comp_id _))
  have hB : ((atlasZPartHChartJfCommDAuxB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ hcommIso).hom.as.app t).toNatTrans.app x =
      (((cellJf.hom.as.app t).toNatTrans.app x).snd) ≫
        (hcommIso.hom.as.app t).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) := by
    dsimp only [atlasZPartHChartJfCommDAuxB]
    exact auxB rJf (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      (StackOver.twoFibreProductSnd p g).left (HodgeAtoms.schemeStackMap ιJf)
      (HodgeAtoms.schemeStackMap (f.fiberι a)) rC (HodgeAtoms.schemeStackMap f) rA cellJf hcommIso x
  have hC : ((atlasZPartHChartJfCommDAuxC p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩).hom.as.app t).toNatTrans.app x = 𝟙 _ := by
    dsimp only [atlasZPartHChartJfCommDAuxC]
    exact auxAssoc4 (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberι a))
      (HodgeAtoms.schemeStackMap f) rA x
  have hCmid : ((atlasZPartHChartJfCommDAuxCmid p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩).hom.as.app t).toNatTrans.app x = 𝟙 _ := by
    dsimp only [atlasZPartHChartJfCommDAuxCmid]
    exact auxAssoc4Inv (HodgeAtoms.schemeStackMap ιJf) (HodgeAtoms.schemeStackMap (f.fiberι a))
      (HodgeAtoms.schemeStackMap f) rA x
  have hCmidB : ((atlasZPartHChartJfCommDAuxCmidB p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT ⟨hqTcommIso⟩ rT rA ⟨hrTisoIso⟩ ⟨hcommIso⟩).hom.as.app t).toNatTrans.app x =
      (rA.app t).toFunctor.map (eqToHom hsch) := by
    dsimp only [atlasZPartHChartJfCommDAuxCmidB]
    refine (auxCmidB (HodgeAtoms.schemeStackMap ιJf) _ rA x).trans ?_
    exact congrArg (rA.app t).toFunctor.map (Subsingleton.elim
      (α := (((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x))).down ⟶
        (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x))).down) _ _)
  have hCmidC : ((atlasZPartHChartJfCommDAuxCmidC (ιJf := ιJf) rA).hom.as.app t).toNatTrans.app x =
      𝟙 _ := by
    dsimp only [atlasZPartHChartJfCommDAuxCmidC, atlasZPartHChartJfAssoc4]
    exact auxAssoc4 (HodgeAtoms.schemeStackMap ιJf)
      (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
      (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) rA x
  have hC2 : ((atlasZPartHChartJfCommDAuxC2 p g g' W A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T qT hqTcommIso rT rA hrTisoIso ⟨hcommIso⟩).hom.as.app t).toNatTrans.app x =
      (hrTisoIso.inv.as.app t).toNatTrans.app
        (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor.obj x)) := by
    dsimp only [atlasZPartHChartJfCommDAuxC2]
    exact auxC2 ((HodgeAtoms.schemeStackMap ιJf).vcomp
        (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)))
      (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) rA rT
      (T.W.inclusionOver Y').left hrTisoIso x
  have combine7 : ∀ {Y0 Y1 Y2 Y3 Y4 Y5 : Y'.X.toSchPseudofunctor.obj t}
      {a : Y0 ⟶ Y1} {b : Y1 ⟶ Y2} {c : Y2 ⟶ Y3} {d : Y3 ⟶ Y4} {e : Y4 ⟶ Y5}
      {a' : Y0 ⟶ Y1} {bc' : Y1 ⟶ Y3} {c1 : Y3 ⟶ Y3} {c2 : Y3 ⟶ Y3}
      {d' : Y3 ⟶ Y4} {c3 : Y4 ⟶ Y4} {e' : Y4 ⟶ Y5},
      a' = a → bc' = b ≫ c → c1 = 𝟙 _ → c2 = 𝟙 _ → d' = d → c3 = 𝟙 _ → e' = e →
      a' ≫ bc' ≫ c1 ≫ c2 ≫ d' ≫ c3 ≫ e' = a ≫ b ≫ c ≫ d ≫ e := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hbc hc1 hc2 hd hc3 he
    rw [ha, hbc, hc1, hc2, hd, hc3, he]; simp only [Category.id_comp, Category.assoc]
  exact combine7 hA hB hC hCmid hCmidB hCmidC hC2

/-- Abstract component evaluation of the 10-step `hrCcoh` 2-cell of strong transformations.
Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfCohCell_app
    {FC FU FH FW FX FV FY FA FUV FY' : SchPseudofunctor.{u}}
    (ψ : FC ⟶ FU) (aW : FU ⟶ FW) (inclW : FW ⟶ FX) (p : FX ⟶ FY)
    (q : FW ⟶ FV) (inclV : FV ⟶ FY) (ρ : FU ⟶ FH) (aH : FH ⟶ FW)
    (f : FC ⟶ FA) (φ : FA ⟶ FUV) (aV : FUV ⟶ FV) (rA : FA ⟶ FY') (g : FY' ⟶ FY)
    (hqisoI : q ≫ inclV ≅ inclW ≫ p)
    (hρisoI : aW ≅ ρ ≫ aH)
    (hrisoI : rA ≫ g ≅ φ ≫ (aV ≫ inclV))
    (sqComm : (ψ ≫ ρ) ≫ (aH ≫ q) ≅ f ≫ (φ ≫ aV))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : FC.obj t) :
    ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator ψ aW inclW).symm p) ≪≫
        (Pseudofunctor.StrongTrans.associator (ψ ≫ aW) inclW p) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ψ ≫ aW) hqisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator (ψ ≫ aW) q inclV).symm ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ψ hρisoI) q) ≪≫
            (Pseudofunctor.StrongTrans.associator ψ (ρ ≫ aH) q ≪≫
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ψ
                (Pseudofunctor.StrongTrans.associator ρ aH q)) ≪≫
              (Pseudofunctor.StrongTrans.associator ψ ρ (aH ≫ q)).symm))
          inclV) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sqComm inclV) ≪≫
        (Pseudofunctor.StrongTrans.associator f (φ ≫ aV) inclV) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f
          (Pseudofunctor.StrongTrans.associator φ aV inclV)) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f hrisoI.symm) ≪≫
        (Pseudofunctor.StrongTrans.associator f rA g).symm).hom.as.app t).toNatTrans.app c) =
      (hqisoI.inv.as.app t).toNatTrans.app ((aW.app t).toFunctor.obj ((ψ.app t).toFunctor.obj c)) ≫
        (inclV.app t).toFunctor.map ((q.app t).toFunctor.map
          ((hρisoI.hom.as.app t).toNatTrans.app ((ψ.app t).toFunctor.obj c))) ≫
        (inclV.app t).toFunctor.map ((sqComm.hom.as.app t).toNatTrans.app c) ≫
        (hrisoI.inv.as.app t).toNatTrans.app ((f.app t).toFunctor.obj c) := by
  have st_comp : ∀ {F G : SchPseudofunctor.{u}} {α β γ : F ⟶ G}
      (m₁ : α ⟶ β) (m₂ : β ⟶ γ) (z : F.obj t),
      ((m₁ ≫ m₂).as.app t).toNatTrans.app z =
        (m₁.as.app t).toNatTrans.app z ≫ (m₂.as.app t).toNatTrans.app z :=
    fun _ _ _ => rfl
  have st_aH : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).hom.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).hom.toNatTrans.app z = _
    exact Cat.associator_hom_app _ _ _ _
  have st_aI : ∀ {F G H I : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I)
      (z : F.obj t),
      (((Pseudofunctor.StrongTrans.associator α β γ).inv.as.app t).toNatTrans.app z) = 𝟙 _ := by
    intro F G H I α β γ z
    change (Bicategory.associator (α.app t) (β.app t) (γ.app t)).inv.toNatTrans.app z = _
    exact Cat.associator_inv_app _ _ _ _
  have st_wL : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) {β γ : G ⟶ H}
      (m : β ⟶ γ) (z : F.obj t),
      (((Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) α m).as.app t).toNatTrans.app z) =
        (m.as.app t).toNatTrans.app ((α.app t).toFunctor.obj z) := by
    intro F G H α β γ m z
    change ((α.app t) ◁ (m.as.app t)).toNatTrans.app z = _
    exact Cat.whiskerLeft_app _ _ _
  have st_wR : ∀ {F G H : SchPseudofunctor.{u}} {α β : F ⟶ G}
      (m : α ⟶ β) (γ : G ⟶ H) (z : F.obj t),
      (((Bicategory.whiskerRight (B := SchPseudofunctor.{u}) m γ).as.app t).toNatTrans.app z) =
        (γ.app t).toFunctor.map ((m.as.app t).toNatTrans.app z) := by
    intro F G H α β m γ z
    change ((m.as.app t) ▷ (γ.app t)).toNatTrans.app z = _
    exact Cat.whiskerRight_app _ _ _
  have id_elim : ∀ {X0 : FX.obj t} {V1 V2 V3 : FV.obj t} {Y4 : FY.obj t}
      (f1 : (p.app t).toFunctor.obj X0 ⟶ (inclV.app t).toFunctor.obj V1)
      (g2 : V1 ⟶ V2) (g3 : V2 ⟶ V3)
      (f4 : (inclV.app t).toFunctor.obj V3 ⟶ Y4),
      (p.app t).toFunctor.map (𝟙 X0) ≫ 𝟙 _ ≫ f1 ≫ 𝟙 _ ≫
        (inclV.app t).toFunctor.map (g2 ≫ 𝟙 V2 ≫ 𝟙 V2 ≫ 𝟙 V2) ≫
        (inclV.app t).toFunctor.map g3 ≫ 𝟙 _ ≫ 𝟙 _ ≫ f4 ≫ 𝟙 Y4 =
      f1 ≫ (inclV.app t).toFunctor.map g2 ≫ (inclV.app t).toFunctor.map g3 ≫ f4 := by
    intro _ _ _ _ _ _ _ _ _
    rw [(p.app t).toFunctor.map_id]
    simp only [Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, st_comp, st_wL, st_wR, st_aH, st_aI]
  exact id_elim _ _ _ _

/-- Pointwise natural isomorphism induced by an isomorphism of strong transformations, with
definitionally transparent `.hom` and `.inv`. Step of `atlas_zpart_hchart_jf_rep`. -/
private def atlasZPartHChartJfNatIso {F G : SchPseudofunctor.{u}} {α β : F ⟶ G}
    (e : α ≅ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (α.app t).toFunctor ≅ (β.app t).toFunctor where
  hom := (e.hom.as.app t).toNatTrans
  inv := (e.inv.as.app t).toNatTrans
  hom_inv_id := by
    have h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)).hom_inv_id
    simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using h
  inv_hom_id := by
    have h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)).inv_hom_id
    simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using h

/-- Master coherence identity relating the `V`-cell `sq.comm` at a point `c` of `C` to the
structure isomorphism of `rC c` in `X ×_Y Y'` via `CohFstIso`, `CohSndIso`, `hqisoI`, `hρisoI`
and `hrisoI`. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfCohMaster {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (A : Scheme.{u}) (C : Scheme.{u}) (φ : A ⟶ U_V) (a : A) (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ψ : C ⟶ U_W) (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (hqisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (hρisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hrisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp (aV.vcomp (V.W.inclusionOver Y).left)))
    (sq : TwoCartesianSquareAt (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (hcohI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
        ((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.W.inclusionOver X).left))
        ((HodgeAtoms.schemeStackMap f).vcomp rA)
        ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
              (W.W.inclusionOver X).left).symm p.left) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
            (W.W.inclusionOver X).left p.left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
            (V.W.inclusionOver Y).left).symm ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ) hρisoI) q.left) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ)
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                    aH q.left)) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
            (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
            (V.W.inclusionOver Y).left) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f)
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
              (V.W.inclusionOver Y).left)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f) hrisoI.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
            g.left).symm)))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : (schemeStack C).toSchPseudofunctor.obj t) :
    ((V.W.inclusionOver Y).left.app t).toFunctor.map ((sq.comm.hom.as.app t).toNatTrans.app c) =
      (hqisoI.hom.as.app t).toNatTrans.app
        ((aH.app t).toFunctor.obj
          (((HodgeAtoms.schemeStackMap ρ).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) ≫
      (p.left.app t).toFunctor.map
        (((W.W.inclusionOver X).left.app t).toFunctor.map
            ((hρisoI.inv.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) ≫
          ((atlasZPartHChartJfCohFstIso p g W V q U_W U_V aW aV A C φ f rA rC ψ H aH ρ
            hqisoI hρisoI hrisoI sq hcohI).inv.as.app t).toNatTrans.app c) ≫
      ((rC.app t).toFunctor.obj c).iso.hom ≫
      (g.left.app t).toFunctor.map
        (((atlasZPartHChartJfCohSndIso p g W V q U_W U_V aW aV A C φ a f rA rC ψ H aH ρ
          hqisoI hρisoI hrisoI sq hcohI).hom.as.app t).toNatTrans.app c) ≫
      (hrisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj c) := by
  have hfst_inv :
      ((atlasZPartHChartJfCohFstIso p g W V q U_W U_V aW aV A C φ f rA rC ψ H aH ρ
          hqisoI hρisoI hrisoI sq hcohI).inv.as.app t).toNatTrans.app c =
        ((hcohI.inv.as.app t).toNatTrans.app c).fst := by
    unfold atlasZPartHChartJfCohFstIso
    change ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ _).inv.as.app t ≫
      hcohI.inv.as.app t ▷ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left).app t).toNatTrans.app c = _
    erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app]
    change 𝟙 _ ≫ ((hcohI.inv.as.app t).toNatTrans.app c).fst = _
    exact Category.id_comp _
  have hsnd_hom :
      ((atlasZPartHChartJfCohSndIso p g W V q U_W U_V aW aV A C φ a f rA rC ψ H aH ρ
          hqisoI hρisoI hrisoI sq hcohI).hom.as.app t).toNatTrans.app c =
        ((hcohI.hom.as.app t).toNatTrans.app c).snd := by
    unfold atlasZPartHChartJfCohSndIso
    change (hcohI.hom.as.app t ▷ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left).app t ≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p.left g.left _ _ _).hom.as.app t).toNatTrans.app c = _
    erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app]
    change ((hcohI.hom.as.app t).toNatTrans.app c).snd ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hfst_inv, hsnd_hom]
  have hw := ((hcohI.hom.as.app t).toNatTrans.app c).w
  have hθ :=
    (TauCeti.Stack.twoFiberProduct.liftIso_hom.{u + 1, u, u, u + 1} p.left g.left
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left))
      ((HodgeAtoms.schemeStackMap f).vcomp rA) _ t c).trans
      (atlasZPartHChartJfCohCell_app (HodgeAtoms.schemeStackMap ψ) aW (W.W.inclusionOver X).left p.left
        q.left (V.W.inclusionOver Y).left (HodgeAtoms.schemeStackMap ρ) aH (HodgeAtoms.schemeStackMap f)
        (HodgeAtoms.schemeStackMap φ) aV rA g.left hqisoI hρisoI hrisoI sq.comm t c)
  have hw' :=
    (congrArg ((p.left.app t).toFunctor.map ((hcohI.hom.as.app t).toNatTrans.app c).fst ≫ ·)
      hθ.symm).trans hw
  have hqnat := (atlasZPartHChartJfNatIso hqisoI t).inv.naturality
    ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))
  change (p.left.app t).toFunctor.map (((W.W.inclusionOver X).left.app t).toFunctor.map
      ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) ≫
    (hqisoI.inv.as.app t).toNatTrans.app
      ((aH.app t).toFunctor.obj (((HodgeAtoms.schemeStackMap ρ).app t).toFunctor.obj
        (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) =
    (hqisoI.inv.as.app t).toNatTrans.app
      ((aW.app t).toFunctor.obj (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) ≫
    ((V.W.inclusionOver Y).left.app t).toFunctor.map ((q.left.app t).toFunctor.map
      ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) at hqnat
  have hcoh_inv_hom :
      ((hcohI.inv.as.app t).toNatTrans.app c).fst ≫ ((hcohI.hom.as.app t).toNatTrans.app c).fst = 𝟙 _ := by
    have hi := ((atlasZPartHChartJfNatIso hcohI t).app c).inv_hom_id
    exact congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hi
  have hρ_inv_hom :
      ((hρisoI.inv.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) ≫
        ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) = 𝟙 _ :=
    ((atlasZPartHChartJfNatIso hρisoI t).app
      (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)).inv_hom_id
  have hq_hom_inv :
      (hqisoI.hom.as.app t).toNatTrans.app
          ((aH.app t).toFunctor.obj (((HodgeAtoms.schemeStackMap ρ).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) ≫
        (hqisoI.inv.as.app t).toNatTrans.app
          ((aH.app t).toFunctor.obj (((HodgeAtoms.schemeStackMap ρ).app t).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c))) = 𝟙 _ :=
    ((atlasZPartHChartJfNatIso hqisoI t).app
      ((aH.app t).toFunctor.obj (((HodgeAtoms.schemeStackMap ρ).app t).toFunctor.obj
        (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)))).hom_inv_id
  have hr_inv_hom :
      (hrisoI.inv.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj c) ≫
        (hrisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj c) = 𝟙 _ :=
    ((atlasZPartHChartJfNatIso hrisoI t).app
      (((HodgeAtoms.schemeStackMap f).app t).toFunctor.obj c)).inv_hom_id
  let inclWT : W.W.toStack.toSchPseudofunctor.obj t ⥤ X.X.toSchPseudofunctor.obj t :=
    ((W.W.inclusionOver X).left.app t).toFunctor
  have hρW_inv_hom :
      inclWT.map ((hρisoI.inv.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) ≫
        inclWT.map ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)) =
      𝟙 _ :=
    (inclWT.map_comp _ _).symm.trans ((congrArg inclWT.map hρ_inv_hom).trans (inclWT.map_id _))
  let pT : X.X.toSchPseudofunctor.obj t ⥤ Y.X.toSchPseudofunctor.obj t := (p.left.app t).toFunctor
  have algebra : ∀ {X0 X1 X2 : X.X.toSchPseudofunctor.obj t}
      {Y1 Y2 Y3 Y4 Y5 : Y.X.toSchPseudofunctor.obj t}
      (f : X0 ⟶ X1) (fi : X1 ⟶ X0) (ρm : X1 ⟶ X2) (ρi : X2 ⟶ X1)
      (q1 : pT.obj X1 ⟶ Y1) (q2 : pT.obj X2 ⟶ Y2) (q2i : Y2 ⟶ pT.obj X2)
      (m : Y1 ⟶ Y2) (s : Y2 ⟶ Y3) (ri : Y3 ⟶ Y4) (r : Y4 ⟶ Y3)
      (rhs1 : pT.obj X0 ⟶ Y5) (rhs2 : Y5 ⟶ Y4),
      fi ≫ f = 𝟙 X1 → ρi ≫ ρm = 𝟙 X2 → q2i ≫ q2 = 𝟙 Y2 → ri ≫ r = 𝟙 Y3 →
      pT.map ρm ≫ q2 = q1 ≫ m →
      pT.map f ≫ q1 ≫ m ≫ s ≫ ri = rhs1 ≫ rhs2 →
      s = q2i ≫ pT.map (ρi ≫ fi) ≫ rhs1 ≫ rhs2 ≫ r := by
    intro X0 X1 X2 Y1 Y2 Y3 Y4 Y5 f fi ρm ρi q1 q2 q2i m s ri r rhs1 rhs2
      hfi hρi hq2 hri hnat hmain
    have h1 : (ρi ≫ fi) ≫ (f ≫ ρm) = 𝟙 X2 := by
      rw [Category.assoc, ← Category.assoc fi, hfi, Category.id_comp, hρi]
    have h2 : pT.map (f ≫ ρm) ≫ q2 ≫ s ≫ ri = rhs1 ≫ rhs2 := by
      rw [pT.map_comp, Category.assoc, ← Category.assoc (pT.map ρm), hnat]
      simpa only [Category.assoc] using hmain
    calc s = q2i ≫ pT.map (𝟙 X2) ≫ q2 ≫ s ≫ ri ≫ r := by
            rw [pT.map_id, Category.id_comp, ← Category.assoc q2i, hq2, Category.id_comp,
              hri, Category.comp_id]
      _ = q2i ≫ pT.map (ρi ≫ fi) ≫ (pT.map (f ≫ ρm) ≫ q2 ≫ s ≫ ri) ≫ r := by
            rw [← h1, pT.map_comp]; simp only [Category.assoc]
      _ = q2i ≫ pT.map (ρi ≫ fi) ≫ rhs1 ≫ rhs2 ≫ r := by
            rw [h2]; simp only [Category.assoc]
  exact algebra
    ((hcohI.hom.as.app t).toNatTrans.app c).fst ((hcohI.inv.as.app t).toNatTrans.app c).fst
    (inclWT.map ((hρisoI.hom.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)))
    (inclWT.map ((hρisoI.inv.as.app t).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app t).toFunctor.obj c)))
    _ _ _ _ _ _ _ _ _ hcoh_inv_hom hρW_inv_hom hq_hom_inv hr_inv_hom hqnat hw'

/-- Component of a pasted pair of square cells at a fibre object. Step of
`atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfPasteCellComponent
    {F G H I J K : SchPseudofunctor.{u}}
    (mA : F ⟶ G) (top : G ⟶ H) (right : H ⟶ I) (left : G ⟶ J) (bottom : J ⟶ I)
    (left' : F ⟶ K) (mC : K ⟶ J)
    (β : @Iso _ Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom))
    (α : @Iso _ Pseudofunctor.StrongTrans.homCategory (mA.vcomp left) (left'.vcomp mC))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj t) :
    (((Pseudofunctor.StrongTrans.associator mA top right) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β) ≪≫
      ((Pseudofunctor.StrongTrans.associator mA left bottom).symm) ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α bottom) ≪≫
      (Pseudofunctor.StrongTrans.associator left' mC bottom)).hom.as.app t).toNatTrans.app x =
      (β.hom.as.app t).toNatTrans.app ((mA.app t).toFunctor.obj x) ≫
        (bottom.app t).toFunctor.map ((α.hom.as.app t).toNatTrans.app x) := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  change ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t ≫
    mA.app t ◁ β.hom.as.app t ≫
    (Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t ≫
    α.hom.as.app t ▷ bottom.app t ≫
    (Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x = _
  repeat' erw [Cat.Hom₂.comp_app]
  have htopAssoc :
      ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t).toNatTrans.app x =
        𝟙 (((right.app t).toFunctor.obj ((top.app t).toFunctor.obj
          ((mA.app t).toFunctor.obj x)))) := by
    change (Bicategory.associator (mA.app t) (top.app t) (right.app t)).hom.toNatTrans.app x = _
    exact Cat.associator_hom_app _ _ _ _
  have hmiddleAssoc :
      ((Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t).toNatTrans.app x =
        𝟙 (((bottom.app t).toFunctor.obj ((left.app t).toFunctor.obj
          ((mA.app t).toFunctor.obj x)))) := by
    change (Bicategory.associator (mA.app t) (left.app t) (bottom.app t)).inv.toNatTrans.app x = _
    exact Cat.associator_inv_app _ _ _ _
  have hbottomAssoc :
      ((Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x =
        𝟙 (((bottom.app t).toFunctor.obj ((mC.app t).toFunctor.obj
          ((left'.app t).toFunctor.obj x)))) := by
    change (Bicategory.associator (left'.app t) (mC.app t) (bottom.app t)).hom.toNatTrans.app x = _
    exact Cat.associator_hom_app _ _ _ _
  erw [htopAssoc, Cat.whiskerLeft_app, hmiddleAssoc, Cat.whiskerRight_app, hbottomAssoc,
    Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

/-- The pasted cell for `sq.comm` with the scheme fibre pullback cell `γ`. Step of
`atlas_zpart_hchart_jf_rep`. -/
private noncomputable def atlasZPartHChartJfPasteCell
    {F G H I J K : SchPseudofunctor.{u}}
    (mA : F ⟶ G) (top : G ⟶ H) (right : H ⟶ I) (left : G ⟶ J) (bottom : J ⟶ I)
    (left' : F ⟶ K) (mC : K ⟶ J)
    (β : @Iso _ Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom))
    (α : @Iso _ Pseudofunctor.StrongTrans.homCategory (mA.vcomp left) (left'.vcomp mC)) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory ((mA.vcomp top).vcomp right)
      (left'.vcomp (mC.vcomp bottom)) :=
  (Pseudofunctor.StrongTrans.associator mA top right) ≪≫
  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β) ≪≫
  ((Pseudofunctor.StrongTrans.associator mA left bottom).symm) ≪≫
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α bottom) ≪≫
  (Pseudofunctor.StrongTrans.associator left' mC bottom)

/-- Pasting two fibrewise comparison equivalences preserves the specified pasted cell. -/
private theorem atlasZPartHChartJfPasteEquiv
    {F G H₁ H I₁ I J₁ J K : SchPseudofunctor.{u}}
    (mA : F ⟶ G) (top₁ : G ⟶ H₁) (top₂ : H₁ ⟶ H)
    (right₁ : H ⟶ I₁) (right₂ : I₁ ⟶ I)
    (left : G ⟶ J) (bottom₁ : J ⟶ J₁) (bottom₂ : J₁ ⟶ I)
    (left' : F ⟶ K) (mC : K ⟶ J)
    (β : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((top₁.vcomp top₂).vcomp (right₁.vcomp right₂))
      (left.vcomp (bottom₁.vcomp bottom₂)))
    (α : @Iso _ Pseudofunctor.StrongTrans.homCategory (mA.vcomp left) (left'.vcomp mC))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (hl : ((twoFibreProductLift.{u, u + 1, u, u + 1} left mC mA left' α).app t).toFunctor.IsEquivalence)
    (hr : ((twoFibreProductLift.{u, u + 1, u, u + 1}
      (right₁.vcomp right₂) (bottom₁.vcomp bottom₂) (top₁.vcomp top₂) left β).app t).toFunctor.IsEquivalence) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      ((mA.app t).toFunctor ⋙ ((top₁.app t).toFunctor ⋙ (top₂.app t).toFunctor))
      (left'.app t).toFunctor
      ((right₁.app t).toFunctor ⋙ (right₂.app t).toFunctor)
      ((mC.app t).toFunctor ⋙ ((bottom₁.app t).toFunctor ⋙ (bottom₂.app t).toFunctor))
      (show ((mA.app t).toFunctor ⋙ ((top₁.app t).toFunctor ⋙ (top₂.app t).toFunctor)) ⋙
            ((right₁.app t).toFunctor ⋙ (right₂.app t).toFunctor) ≅
          (left'.app t).toFunctor ⋙
            ((mC.app t).toFunctor ⋙ ((bottom₁.app t).toFunctor ⋙ (bottom₂.app t).toFunctor)) from
        atlasZPartHChartJfNatIso
          (atlasZPartHChartJfPasteCell mA (top₁.vcomp top₂) (right₁.vcomp right₂)
            left (bottom₁.vcomp bottom₂) left' mC β α) t)).IsEquivalence := by
  let : Category.{u, u+1} (F.obj t) := (F.obj t).str
  let : Category.{u, u+1} (G.obj t) := (G.obj t).str
  let : Category.{u, u+1} (H₁.obj t) := (H₁.obj t).str
  let : Category.{u, u+1} (H.obj t) := (H.obj t).str
  let : Category.{u, u+1} (I₁.obj t) := (I₁.obj t).str
  let : Category.{u, u+1} (I.obj t) := (I.obj t).str
  let : Category.{u, u+1} (J₁.obj t) := (J₁.obj t).str
  let : Category.{u, u+1} (J.obj t) := (J.obj t).str
  let : Category.{u, u+1} (K.obj t) := (K.obj t).str
  let a := (mA.app t).toFunctor
  let u := (left'.app t).toFunctor
  let p := (left.app t).toFunctor
  let b := (mC.app t).toFunctor
  let a' := (top₁.app t).toFunctor ⋙ (top₂.app t).toFunctor
  let p' := (right₁.app t).toFunctor ⋙ (right₂.app t).toFunctor
  let b' := (bottom₁.app t).toFunctor ⋙ (bottom₂.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ b := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α t)
  let βt : a' ⋙ p' ≅ p ⋙ b' := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  have hl' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p b αt).IsEquivalence := by
    rw [← twoFibreProductLift_app_eq_squareComparison α t]
    exact hl
  have hr' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a' p p' b' βt).IsEquivalence := by
    erw [← twoFibreProductLift_app_eq_squareComparison β t]
    exact hr
  have := hr'
  have hpasted := (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff a u p b αt a' p' b' βt).2 hl'
  have hcell : (show (a ⋙ a') ⋙ p' ≅ u ⋙ (b ⋙ b') from
      atlasZPartHChartJfNatIso
        (atlasZPartHChartJfPasteCell mA (top₁.vcomp top₂) (right₁.vcomp right₂)
          left (bottom₁.vcomp bottom₂) left' mC β α) t) =
      Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p b αt a' p' b' βt := by
    ext x
    rw [Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app]
    dsimp only [αt, βt, a, b']
    have hβ := toNatIso_isoApp_hom_app β t ((mA.app t).toFunctor.obj x)
    have hα := toNatIso_isoApp_hom_app α t x
    exact (atlasZPartHChartJfPasteCellComponent mA (top₁.vcomp top₂) (right₁.vcomp right₂)
      left (bottom₁.vcomp bottom₂) left' mC β α t x).trans
      (congrArg₂ (· ≫ ·) hβ.symm (congrArg ((bottom₁.vcomp bottom₂).app t).toFunctor.map hα.symm))
  rw [hcell]
  exact hpasted

/-- Any cell of a scheme pullback square induces an equivalence on test schemes. -/
private theorem atlasZPartHChartJfSchemePullbackEquiv
    {A C S : Scheme.{u}} (f : C ⟶ A) (s : S ⟶ A)
    (γ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap (Limits.pullback.fst f s)).vcomp (HodgeAtoms.schemeStackMap f))
      ((HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)).vcomp (HodgeAtoms.schemeStackMap s)))
    (b : Scheme.{u}ᵒᵖ) :
    ((twoFibreProductLift.{u, u + 1, u, u + 1} (HodgeAtoms.schemeStackMap f)
      (HodgeAtoms.schemeStackMap s) (HodgeAtoms.schemeStackMap (Limits.pullback.fst f s))
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)) γ).app ⟨b⟩).toFunctor.IsEquivalence := by
  have homSub : ∀ {S' : Scheme.{u}} {t' : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S').toSchPseudofunctor.obj t'} (f g : x ⟶ y), f = g := by
    intro S' t' x y f g
    exact Subsingleton.elim (α := x.down ⟶ y.down) f g
  obtain ⟨cell, hcell⟩ := (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback f s)).exists_lift_isEquivalence
  have hγcell : γ = cell := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b'
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact homSub _ _
  rw [hγcell]
  exact hcell b

/-- The specified paste of a chart square and a scheme pullback is fibrewise an equivalence. -/
private theorem atlasZPartHChartJfChartPasteEquiv
    {A C H S : Scheme.{u}} {H₁ I₁ I J₁ : SchPseudofunctor.{u}}
    (f : C ⟶ A) (s : S ⟶ A)
    (top₁ : (schemeStack C).toSchPseudofunctor ⟶ H₁)
    (top₂ : H₁ ⟶ (schemeStack H).toSchPseudofunctor)
    (right₁ : (schemeStack H).toSchPseudofunctor ⟶ I₁)
    (right₂ : I₁ ⟶ I)
    (bottom₁ : (schemeStack A).toSchPseudofunctor ⟶ J₁)
    (bottom₂ : J₁ ⟶ I)
    (sq : TwoCartesianSquareAt (right₁.vcomp right₂) (bottom₁.vcomp bottom₂)
      (top₁.vcomp top₂) (HodgeAtoms.schemeStackMap f))
    (γ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap (Limits.pullback.fst f s)).vcomp (HodgeAtoms.schemeStackMap f))
      ((HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)).vcomp (HodgeAtoms.schemeStackMap s)))
    (b : Scheme.{u}ᵒᵖ) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (((HodgeAtoms.schemeStackMap (Limits.pullback.fst f s)).app ⟨b⟩).toFunctor ⋙
        ((top₁.app ⟨b⟩).toFunctor ⋙ (top₂.app ⟨b⟩).toFunctor))
      ((HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)).app ⟨b⟩).toFunctor
      ((right₁.app ⟨b⟩).toFunctor ⋙ (right₂.app ⟨b⟩).toFunctor)
      (((HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor ⋙
        ((bottom₁.app ⟨b⟩).toFunctor ⋙ (bottom₂.app ⟨b⟩).toFunctor))
      (show (((HodgeAtoms.schemeStackMap (Limits.pullback.fst f s)).app ⟨b⟩).toFunctor ⋙
            ((top₁.app ⟨b⟩).toFunctor ⋙ (top₂.app ⟨b⟩).toFunctor)) ⋙
            ((right₁.app ⟨b⟩).toFunctor ⋙ (right₂.app ⟨b⟩).toFunctor) ≅
          ((HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)).app ⟨b⟩).toFunctor ⋙
            (((HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor ⋙
              ((bottom₁.app ⟨b⟩).toFunctor ⋙ (bottom₂.app ⟨b⟩).toFunctor)) from
        atlasZPartHChartJfNatIso
          (atlasZPartHChartJfPasteCell (HodgeAtoms.schemeStackMap (Limits.pullback.fst f s))
            (top₁.vcomp top₂) (right₁.vcomp right₂) (HodgeAtoms.schemeStackMap f)
            (bottom₁.vcomp bottom₂)
            (HodgeAtoms.schemeStackMap (Limits.pullback.snd f s)) (HodgeAtoms.schemeStackMap s)
            sq.comm γ) ⟨b⟩)).IsEquivalence := by
  have hr := twoCartesianSquareAt_lift_app_isEquivalence sq.square (top₁.vcomp top₂)
    (HodgeAtoms.schemeStackMap f) sq.apex_eq sq.fst_heq sq.snd_heq ⟨b⟩
  rw [TwoCartesianSquareAt.mk_eq sq] at hr
  exact atlasZPartHChartJfPasteEquiv
    (HodgeAtoms.schemeStackMap (Limits.pullback.fst f s)) top₁ top₂ right₁ right₂
    (HodgeAtoms.schemeStackMap f) bottom₁ bottom₂
    (HodgeAtoms.schemeStackMap (Limits.pullback.snd f s))
    (HodgeAtoms.schemeStackMap s) sq.comm γ ⟨b⟩
    (atlasZPartHChartJfSchemePullbackEquiv f s γ b) hr

/-- Unpack a `squareComparison` equivalence into plain fullness and essential surjectivity
properties on the underlying categories. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfEquivToFullEssSurj
    {CF CH CSpec CV : Type*} [Category CF] [Category CH] [Category CSpec] [Category CV]
    (topS : CF ⥤ CH) (toSpec : CF ⥤ CSpec) (P : CH ⥤ CV) (Q : CSpec ⥤ CV)
    (α : topS ⋙ P ≅ toSpec ⋙ Q)
    (hEq : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison topS toSpec P Q α).IsEquivalence) :
    (∀ (v₁ v₂ : CF) (fh : topS.obj v₁ ⟶ topS.obj v₂) (fs : toSpec.obj v₁ ⟶ toSpec.obj v₂),
      P.map fh ≫ α.hom.app v₂ = α.hom.app v₁ ≫ Q.map fs → Nonempty (v₁ ⟶ v₂)) ∧
    (∀ (h : CH) (s : CSpec) (e : P.obj h ≅ Q.obj s),
      ∃ (v : CF) (eh : topS.obj v ≅ h) (es : toSpec.obj v ≅ s),
        P.map eh.hom ≫ e.hom = α.hom.app v ≫ Q.map es.hom) := by
  let compS := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison topS toSpec P Q α
  have := hEq
  refine ⟨fun v₁ v₂ fh fs hcompat => ?_, fun h s e => ?_⟩
  · exact ⟨compS.preimage (show compS.obj v₁ ⟶ compS.obj v₂ from ⟨fh, fs, hcompat⟩)⟩
  · let w : CategoryTheory.Limits.CategoricalPullback P Q := ⟨h, s, e⟩
    let v := compS.objPreimage w
    let iso : compS.obj v ≅ w := compS.objObjPreimageIso w
    exact ⟨v, (CategoryTheory.Limits.CategoricalPullback.π₁ P Q).mapIso iso,
      (CategoryTheory.Limits.CategoricalPullback.π₂ P Q).mapIso iso, iso.hom.w⟩

/-- The pasted chart comparison at a test scheme yields plain fullness and essential
surjectivity properties with respect to the pasted 2-cell. -/
private theorem atlasZPartHChartJfSpecialPasteEquiv {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V H A C : Scheme.{u}) (aW : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (ρ : U_W ⟶ H) (ψ : C ⟶ U_W) (φ : A ⟶ U_V) (f : C ⟶ A) (a : A)
    (sq : TwoCartesianSquareAt (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (b : Scheme.{u}ᵒᵖ) :
    (∀ (v₁ v₂ : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
      (hsch₁ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) =
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁))
      (hsch₂ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) =
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂))
      (fh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁)) ⟶
          ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂)))
      (fs : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁ ⟶
          ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂),
      (q.left.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map fh) ≫
        (sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) ≫
        (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₂)) =
      ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) ≫
        (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₁))) ≫
        (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map fs)) →
      Nonempty (v₁ ⟶ v₂)) ∧
    (∀ (h : (schemeStack H).toSchPseudofunctor.obj ⟨b⟩)
      (s : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj ⟨b⟩)
      (e : (q.left.app ⟨b⟩).toFunctor.obj ((aW.app ⟨b⟩).toFunctor.obj h) ≅
        (aV.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj s))),
      ∃ (v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
        (eh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v)) ≅ h)
        (es : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v ≅ s),
        ∀ (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) =
            ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v)),
          (q.left.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map eh.hom) ≫ e.hom =
          ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
              (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) ≫
            (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch))) ≫
            (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
              (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map es.hom))) := by
  let γ := schemeStackSquareCell f (A.fromSpecResidueField a)
    (f.fiberToSpecResidueField a) (f.fiberι a)
    (IsPullback.of_hasPullback f (A.fromSpecResidueField a))
  have hEq := atlasZPartHChartJfChartPasteEquiv (I₁ := W.W.toStack.toSchPseudofunctor)
    (I := V.W.toStack.toSchPseudofunctor) f (A.fromSpecResidueField a)
    (HodgeAtoms.schemeStackMap ψ) (HodgeAtoms.schemeStackMap ρ)
    aW (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from q.left)
    (HodgeAtoms.schemeStackMap φ) aV sq γ b
  have hFE := atlasZPartHChartJfEquivToFullEssSurj _ _ _ _ _ hEq
  have homSubA : ∀ {x y : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩} (u v : x ⟶ y), u = v :=
    fun {x y} u v => Subsingleton.elim (α := x.down ⟶ y.down) u v
  have hα_eq : ∀ (v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
      (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) =
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v)),
      ((atlasZPartHChartJfPasteCell (HodgeAtoms.schemeStackMap (f.fiberι a))
          ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
          (aW.vcomp q.left) (HodgeAtoms.schemeStackMap f)
          ((HodgeAtoms.schemeStackMap φ).vcomp aV)
          (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
          (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) sq.comm γ).hom.as.app ⟨b⟩).toNatTrans.app v =
        (sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) ≫
        (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch)) := by
    intro v hsch
    have hp := atlasZPartHChartJfPasteCellComponent
      (HodgeAtoms.schemeStackMap (f.fiberι a))
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (aW.vcomp q.left) (HodgeAtoms.schemeStackMap f)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
      (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) sq.comm γ ⟨b⟩ v
    have hγ : (γ.hom.as.app ⟨b⟩).toNatTrans.app v = eqToHom hsch := homSubA _ _
    exact hp.trans (by rw [hγ]; rfl)
  refine ⟨fun v₁ v₂ hsch₁ hsch₂ fh fs hcompat => ?_, fun h s e => ?_⟩
  · apply hFE.1 v₁ v₂ fh fs
    show (q.left.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map fh) ≫
        ((atlasZPartHChartJfPasteCell (HodgeAtoms.schemeStackMap (f.fiberι a))
            ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
            (aW.vcomp q.left) (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV)
            (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
            (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) sq.comm γ).hom.as.app ⟨b⟩).toNatTrans.app v₂ =
      ((atlasZPartHChartJfPasteCell (HodgeAtoms.schemeStackMap (f.fiberι a))
            ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
            (aW.vcomp q.left) (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV)
            (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
            (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) sq.comm γ).hom.as.app ⟨b⟩).toNatTrans.app v₁ ≫
        (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map fs))
    rw [hα_eq v₁ hsch₁, hα_eq v₂ hsch₂]
    exact hcompat
  · obtain ⟨v, eh, es, hw⟩ := hFE.2 h s e
    refine ⟨v, eh, es, fun hsch => ?_⟩
    have hw' : (q.left.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map eh.hom) ≫ e.hom =
        ((atlasZPartHChartJfPasteCell (HodgeAtoms.schemeStackMap (f.fiberι a))
            ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
            (aW.vcomp q.left) (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV)
            (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
            (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)) sq.comm γ).hom.as.app ⟨b⟩).toNatTrans.app v ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map es.hom)) := hw
    rw [hα_eq v hsch] at hw'
    exact hw'


/-- A faithful pullback-valued functor detects identities from both projections. -/
private theorem atlasZPartHChartJfJointIdentity {Z W T X Y B : Type*} [Category Z] [Category W] [Category T]
    [Category X] [Category Y] [Category B]
    (p : X ⥤ B) (g : Y ⥤ B) (k : Z ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (f : Z ⥤ W) (q : Z ⥤ T) (iw : W ⥤ X) (it : T ⥤ Y)
    (ew : f ⋙ iw ≅ k ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g)
    (et : q ⋙ it ≅ k ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g)
    (hk : k.Faithful) {z : Z} (m : z ⟶ z)
    (hf : f.map m = 𝟙 _) (hq : q.map m = 𝟙 _) : m = 𝟙 z := by
  letI := hk
  apply k.map_injective
  rw [k.map_id]
  apply CategoryTheory.Limits.CategoricalPullback.Hom.ext
  · change (k.map m).fst = 𝟙 _
    have nw := ew.hom.naturality m
    change iw.map (f.map m) ≫ ew.hom.app z = ew.hom.app z ≫ (k.map m).fst at nw
    rw [hf, iw.map_id, Category.id_comp] at nw
    apply (cancel_epi (ew.hom.app z)).1
    exact nw.symm.trans (Category.comp_id (ew.hom.app z)).symm
  · change (k.map m).snd = 𝟙 _
    have nt := et.hom.naturality m
    change it.map (q.map m) ≫ et.hom.app z = et.hom.app z ≫ (k.map m).snd at nt
    rw [hq, it.map_id, Category.id_comp] at nt
    apply (cancel_epi (et.hom.app z)).1
    exact nt.symm.trans (Category.comp_id (et.hom.app z)).symm


/-- Abstract fullness of the square comparison at a test scheme, stated purely on plain
categories. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfAbstractFull
    {J F C A H S Z W T V X Y Y' : Type*}
    [Category J] [Category F] [Category C] [Category A] [Category H] [Category S]
    [Category Z] [Category W] [Category T] [Category V] [Category X] [Category Y] [Category Y']
    (p : X ⥤ Y) (g : Y' ⥤ Y)
    (inclW : W ⥤ X) (inclV : V ⥤ Y) (inclT : T ⥤ Y')
    (inclZ : Z ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (fZ : Z ⥤ W) (qT : Z ⥤ T) (q : W ⥤ V)
    (aH : H ⥤ W) (rT : S ⥤ T) (rA : A ⥤ Y')
    (rJf : J ⥤ Z) (ιJf : J ⥤ F) (fib : F ⥤ C)
    (rC : C ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (topS : F ⥤ H) (toSpec : F ⥤ S) (fromSpec : S ⥤ A) (f : C ⥤ A) (φaV : A ⥤ V)
    (aL : J ⥤ CategoryTheory.Limits.CategoricalPullback fZ aH)
    (uD : J ⥤ S)
    (αD : aL ⋙ (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) ≅ uD ⋙ rT)
    (sIso : ∀ v : F, q.obj (aH.obj (topS.obj v)) ⟶ φaV.obj (fromSpec.obj (toSpec.obj v)))
    (hinclZ : inclZ.Faithful) (hinclV : inclV.Faithful)
    (hS_full : ∀ (v₁ v₂ : F) (fh : topS.obj v₁ ⟶ topS.obj v₂) (fs : toSpec.obj v₁ ⟶ toSpec.obj v₂),
      q.map (aH.map fh) ≫ sIso v₂ = sIso v₁ ≫ φaV.map (fromSpec.map fs) → Nonempty (v₁ ⟶ v₂))
    (hF_eqOfHom : ∀ {u v : F}, (u ⟶ v) → u = v)
    (hH_eqOfHom : ∀ {u v : H}, (u ⟶ v) → u = v)
    (hH_homSub : ∀ {u v : H} (a b : u ⟶ v), a = b)
    (hS_eqOfHom : ∀ {u v : S}, (u ⟶ v) → u = v)
    (hS_homSub : ∀ {u v : S} (a b : u ⟶ v), a = b)
    (hιJf_inj : ∀ {x y : J}, ιJf.obj x = ιJf.obj y → x = y)
    (schEqF : ∀ v : F, f.obj (fib.obj v) = fromSpec.obj (toSpec.obj v))
    (aL_obj_fst : ∀ x : J, (aL.obj x).fst = rJf.obj x)
    (aL_obj_snd : ∀ x : J, (aL.obj x).snd = topS.obj (ιJf.obj x))
    (uD_obj : ∀ x : J, uD.obj x = toSpec.obj (ιJf.obj x))
    (eQ : q ⋙ inclV ≅ inclW ⋙ p)
    (eX : fZ ⋙ inclW ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g)
    (eT : qT ⋙ inclT ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g)
    (eR : rT ⋙ inclT ≅ fromSpec ⋙ rA)
    (eA : rA ⋙ g ≅ φaV ⋙ inclV)
    (eF : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g ≅ topS ⋙ aH ⋙ inclW)
    (eC : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g ≅ (fib ⋙ f) ⋙ rA)
    (eCellJf : rJf ⋙ inclZ ≅ ιJf ⋙ (fib ⋙ rC))
    (hCohMaster : ∀ v : F,
      inclV.map (sIso v) =
        eQ.hom.app (aH.obj (topS.obj v)) ≫
        p.map (eF.inv.app v) ≫
        ((fib ⋙ rC).obj v).iso.hom ≫
        g.map (eC.hom.app v) ≫
        g.map (rA.map (eqToHom (schEqF v))) ≫
        eA.hom.app (fromSpec.obj (toSpec.obj v)))
    (hIsoW_comp : ∀ x : J,
      inclW.map (aL.obj x).iso.hom =
        inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫
        eX.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).fst ≫
        eF.hom.app (ιJf.obj x) ≫
        inclW.map (aH.map (eqToHom (aL_obj_snd x).symm)))
    (hCommD_comp : ∀ x : J,
      inclT.map (αD.hom.app x) =
        inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫
        eT.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).snd ≫
        eC.hom.app (ιJf.obj x) ≫
        rA.map (eqToHom (schEqF (ιJf.obj x))) ≫
        rA.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫
        eR.inv.app (uD.obj x)) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison aL uD
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT αD).Full := by
  let G := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison aL uD
    (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT αD
  let eQ_hom (w : W) : inclV.obj (q.obj w) ⟶ p.obj (inclW.obj w) := eQ.hom.app w
  let eX_hom (z : Z) : inclW.obj (fZ.obj z) ⟶ (inclZ.obj z).fst := eX.hom.app z
  let eT_hom (z : Z) : inclT.obj (qT.obj z) ⟶ (inclZ.obj z).snd := eT.hom.app z
  let eT_inv (z : Z) : (inclZ.obj z).snd ⟶ inclT.obj (qT.obj z) := eT.inv.app z
  let eR_hom (s : S) : inclT.obj (rT.obj s) ⟶ rA.obj (fromSpec.obj s) := eR.hom.app s
  let eR_inv (s : S) : rA.obj (fromSpec.obj s) ⟶ inclT.obj (rT.obj s) := eR.inv.app s
  let eA_hom (a : A) : g.obj (rA.obj a) ⟶ inclV.obj (φaV.obj a) := eA.hom.app a
  let eF_hom (v : F) : (rC.obj (fib.obj v)).fst ⟶ inclW.obj (aH.obj (topS.obj v)) := eF.hom.app v
  let eF_inv (v : F) : inclW.obj (aH.obj (topS.obj v)) ⟶ (rC.obj (fib.obj v)).fst := eF.inv.app v
  let eC_hom (v : F) : (rC.obj (fib.obj v)).snd ⟶ rA.obj (f.obj (fib.obj v)) := eC.hom.app v
  let cell_hom (x : J) : inclZ.obj (rJf.obj x) ⟶ rC.obj (fib.obj (ιJf.obj x)) := eCellJf.hom.app x
  let cell_inv (x : J) : rC.obj (fib.obj (ιJf.obj x)) ⟶ inclZ.obj (rJf.obj x) := eCellJf.inv.app x
  let αD_hom (x : J) : qT.obj (aL.obj x).fst ⟶ rT.obj (uD.obj x) := αD.hom.app x
  let w_iso (w : CategoryTheory.Limits.CategoricalPullback
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT) :
      qT.obj w.fst.fst ⟶ rT.obj w.snd := w.iso.hom
  let eY : ∀ w : CategoryTheory.Limits.CategoricalPullback
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT,
      inclV.obj (q.obj (aH.obj w.fst.snd)) ⟶ inclV.obj (φaV.obj (fromSpec.obj w.snd)) := fun w =>
    eQ_hom (aH.obj w.fst.snd) ≫
    p.map (inclW.map w.fst.iso.inv) ≫
    p.map (eX_hom w.fst.fst) ≫
    (inclZ.obj w.fst.fst).iso.hom ≫
    g.map (eT_inv w.fst.fst) ≫
    g.map (inclT.map (w_iso w)) ≫
    g.map (eR_hom w.snd) ≫
    eA_hom (fromSpec.obj w.snd)
  have eY_nat : ∀ {w1 w2 : CategoryTheory.Limits.CategoricalPullback
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT} (m : w1 ⟶ w2),
      inclV.map (q.map (aH.map m.fst.snd)) ≫ eY w2 =
        eY w1 ≫ inclV.map (φaV.map (fromSpec.map m.snd)) := by
    intro w1 w2 m
    have h1 : inclV.map (q.map (aH.map m.fst.snd)) ≫ eQ_hom (aH.obj w2.fst.snd) =
        eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map (aH.map m.fst.snd)) :=
      eQ.hom.naturality (aH.map m.fst.snd)
    have h2 : aH.map m.fst.snd ≫ w2.fst.iso.inv = w1.fst.iso.inv ≫ fZ.map m.fst.fst := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact m.fst.w.symm
    have h3 : inclW.map (fZ.map m.fst.fst) ≫ eX_hom w2.fst.fst =
        eX_hom w1.fst.fst ≫ (inclZ.map m.fst.fst).fst :=
      eX.hom.naturality m.fst.fst
    have h4 : p.map (inclZ.map m.fst.fst).fst ≫ (inclZ.obj w2.fst.fst).iso.hom =
        (inclZ.obj w1.fst.fst).iso.hom ≫ g.map (inclZ.map m.fst.fst).snd :=
      (inclZ.map m.fst.fst).w
    have h5 : (inclZ.map m.fst.fst).snd ≫ eT_inv w2.fst.fst =
        eT_inv w1.fst.fst ≫ inclT.map (qT.map m.fst.fst) :=
      eT.inv.naturality m.fst.fst
    have h6 : qT.map m.fst.fst ≫ w_iso w2 = w_iso w1 ≫ rT.map m.snd := m.w
    have h7 : inclT.map (rT.map m.snd) ≫ eR_hom w2.snd =
        eR_hom w1.snd ≫ rA.map (fromSpec.map m.snd) :=
      eR.hom.naturality m.snd
    have h8 : g.map (rA.map (fromSpec.map m.snd)) ≫ eA_hom (fromSpec.obj w2.snd) =
        eA_hom (fromSpec.obj w1.snd) ≫ inclV.map (φaV.map (fromSpec.map m.snd)) :=
      eA.hom.naturality (fromSpec.map m.snd)
    dsimp only [eY]
    calc inclV.map (q.map (aH.map m.fst.snd)) ≫
          eQ_hom (aH.obj w2.fst.snd) ≫ p.map (inclW.map w2.fst.iso.inv) ≫ p.map (eX_hom w2.fst.fst) ≫
          (inclZ.obj w2.fst.fst).iso.hom ≫ g.map (eT_inv w2.fst.fst) ≫ g.map (inclT.map (w_iso w2)) ≫
          g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd)
        = (inclV.map (q.map (aH.map m.fst.snd)) ≫ eQ_hom (aH.obj w2.fst.snd)) ≫
          p.map (inclW.map w2.fst.iso.inv) ≫ p.map (eX_hom w2.fst.fst) ≫
          (inclZ.obj w2.fst.fst).iso.hom ≫ g.map (eT_inv w2.fst.fst) ≫ g.map (inclT.map (w_iso w2)) ≫
          g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫
          (p.map (inclW.map (aH.map m.fst.snd)) ≫ p.map (inclW.map w2.fst.iso.inv)) ≫
          p.map (eX_hom w2.fst.fst) ≫ (inclZ.obj w2.fst.fst).iso.hom ≫ g.map (eT_inv w2.fst.fst) ≫
          g.map (inclT.map (w_iso w2)) ≫ g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by
          rw [h1]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫
          (p.map (inclW.map (fZ.map m.fst.fst)) ≫ p.map (eX_hom w2.fst.fst)) ≫
          (inclZ.obj w2.fst.fst).iso.hom ≫ g.map (eT_inv w2.fst.fst) ≫
          g.map (inclT.map (w_iso w2)) ≫ g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by
          rw [← p.map_comp, ← inclW.map_comp, h2, inclW.map_comp, p.map_comp]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫ p.map (eX_hom w1.fst.fst) ≫
          (p.map (inclZ.map m.fst.fst).fst ≫ (inclZ.obj w2.fst.fst).iso.hom) ≫ g.map (eT_inv w2.fst.fst) ≫
          g.map (inclT.map (w_iso w2)) ≫ g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by
          rw [← p.map_comp, h3, p.map_comp]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫ p.map (eX_hom w1.fst.fst) ≫
          (inclZ.obj w1.fst.fst).iso.hom ≫
          (g.map (inclZ.map m.fst.fst).snd ≫ g.map (eT_inv w2.fst.fst)) ≫
          g.map (inclT.map (w_iso w2)) ≫ g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by
          rw [h4]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫ p.map (eX_hom w1.fst.fst) ≫
          (inclZ.obj w1.fst.fst).iso.hom ≫ g.map (eT_inv w1.fst.fst) ≫
          (g.map (inclT.map (qT.map m.fst.fst)) ≫ g.map (inclT.map (w_iso w2))) ≫
          g.map (eR_hom w2.snd) ≫ eA_hom (fromSpec.obj w2.snd) := by
          rw [← g.map_comp, h5, g.map_comp]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫ p.map (eX_hom w1.fst.fst) ≫
          (inclZ.obj w1.fst.fst).iso.hom ≫ g.map (eT_inv w1.fst.fst) ≫ g.map (inclT.map (w_iso w1)) ≫
          (g.map (inclT.map (rT.map m.snd)) ≫ g.map (eR_hom w2.snd)) ≫
          eA_hom (fromSpec.obj w2.snd) := by
          rw [← g.map_comp, ← inclT.map_comp, h6, inclT.map_comp, g.map_comp]; simp only [Category.assoc]
      _ = eQ_hom (aH.obj w1.fst.snd) ≫ p.map (inclW.map w1.fst.iso.inv) ≫ p.map (eX_hom w1.fst.fst) ≫
          (inclZ.obj w1.fst.fst).iso.hom ≫ g.map (eT_inv w1.fst.fst) ≫ g.map (inclT.map (w_iso w1)) ≫
          g.map (eR_hom w1.snd) ≫
          (g.map (rA.map (fromSpec.map m.snd)) ≫ eA_hom (fromSpec.obj w2.snd)) := by
          rw [← g.map_comp, h7, g.map_comp]; simp only [Category.assoc]
      _ = _ := by
          rw [h8]; simp only [Category.assoc]
  have eY_obj : ∀ z : J,
      eY (G.obj z) =
        inclV.map (q.map (aH.map (eqToHom (aL_obj_snd z)))) ≫
        inclV.map (sIso (ιJf.obj z)) ≫
        inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj z).symm))) := by
    intro z
    have hW_inv : inclW.map (aL.obj z).iso.inv ≫ eX_hom (aL.obj z).fst =
        inclW.map (aH.map (eqToHom (aL_obj_snd z))) ≫ eF_inv (ιJf.obj z) ≫
        (cell_inv z).fst ≫ (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst := by
      have hXnat : inclW.map (fZ.map (eqToHom (aL_obj_fst z))) ≫ eX_hom (rJf.obj z) =
          eX_hom (aL.obj z).fst ≫ (inclZ.map (eqToHom (aL_obj_fst z))).fst :=
        eX.hom.naturality (eqToHom (aL_obj_fst z))
      have hW : inclW.map (aL.obj z).iso.hom =
          inclW.map (fZ.map (eqToHom (aL_obj_fst z))) ≫ eX_hom (rJf.obj z) ≫
            (cell_hom z).fst ≫ eF_hom (ιJf.obj z) ≫
            inclW.map (aH.map (eqToHom (aL_obj_snd z).symm)) :=
        hIsoW_comp z
      rw [← Category.assoc _ (eX_hom _), hXnat, Category.assoc] at hW
      have hinv : (inclW.mapIso (aL.obj z).iso).inv ≫ (inclW.mapIso (aL.obj z).iso).hom = 𝟙 _ :=
        (inclW.mapIso (aL.obj z).iso).inv_hom_id
      have hW2 : inclW.map (aL.obj z).iso.inv ≫ eX_hom (aL.obj z).fst ≫
          ((inclZ.map (eqToHom (aL_obj_fst z))).fst ≫ (cell_hom z).fst ≫
            eF_hom (ιJf.obj z) ≫ inclW.map (aH.map (eqToHom (aL_obj_snd z).symm))) = 𝟙 _ := by
        rw [← hW]
        exact hinv
      have hright :
          ((inclZ.map (eqToHom (aL_obj_fst z))).fst ≫ (cell_hom z).fst ≫
            eF_hom (ιJf.obj z) ≫ inclW.map (aH.map (eqToHom (aL_obj_snd z).symm))) ≫
          (inclW.map (aH.map (eqToHom (aL_obj_snd z))) ≫ eF_inv (ιJf.obj z) ≫
            (cell_inv z).fst ≫ (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst) = 𝟙 _ := by
        have hcell_hom : (cell_hom z).fst ≫ (cell_inv z).fst = 𝟙 _ :=
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst (eCellJf.hom_inv_id_app z)
        have hF_hom : eF_hom (ιJf.obj z) ≫ eF_inv (ιJf.obj z) = 𝟙 _ :=
          eF.hom_inv_id_app (ιJf.obj z)
        have hz_hom : (inclZ.map (eqToHom (aL_obj_fst z))).fst ≫
            (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst = 𝟙 _ := by
          have hi : inclZ.map (eqToHom (aL_obj_fst z)) ≫ inclZ.map (eqToHom (aL_obj_fst z).symm) = 𝟙 _ := by
            rw [← inclZ.map_comp, eqToHom_trans, eqToHom_refl, inclZ.map_id]
          exact congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hi
        simp only [Category.assoc]
        rw [← Category.assoc (inclW.map (aH.map (eqToHom (aL_obj_snd z).symm))),
          ← inclW.map_comp, ← aH.map_comp, eqToHom_trans, eqToHom_refl, aH.map_id,
          inclW.map_id, Category.id_comp,
          ← Category.assoc (eF_hom (ιJf.obj z)), hF_hom, Category.id_comp,
          ← Category.assoc (cell_hom z).fst, hcell_hom, Category.id_comp, hz_hom]
      calc inclW.map (aL.obj z).iso.inv ≫ eX_hom (aL.obj z).fst
          = (inclW.map (aL.obj z).iso.inv ≫ eX_hom (aL.obj z).fst) ≫ 𝟙 _ :=
            (Category.comp_id _).symm
        _ = (inclW.map (aL.obj z).iso.inv ≫ eX_hom (aL.obj z).fst ≫
              ((inclZ.map (eqToHom (aL_obj_fst z))).fst ≫ (cell_hom z).fst ≫
                eF_hom (ιJf.obj z) ≫ inclW.map (aH.map (eqToHom (aL_obj_snd z).symm)))) ≫
            (inclW.map (aH.map (eqToHom (aL_obj_snd z))) ≫ eF_inv (ιJf.obj z) ≫
              (cell_inv z).fst ≫ (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst) := by
            rw [← hright]
            simp only [Category.assoc]
        _ = _ := by
            rw [hW2, Category.id_comp]
    have hT_part : eT_inv (aL.obj z).fst ≫ inclT.map (αD_hom z) ≫ eR_hom (uD.obj z) =
        (inclZ.map (eqToHom (aL_obj_fst z))).snd ≫ (cell_hom z).snd ≫
        eC_hom (ιJf.obj z) ≫ rA.map (eqToHom (schEqF (ιJf.obj z))) ≫
        rA.map (fromSpec.map (eqToHom (uD_obj z).symm)) := by
      have hTnat : inclT.map (qT.map (eqToHom (aL_obj_fst z))) ≫ eT_hom (rJf.obj z) =
          eT_hom (aL.obj z).fst ≫ (inclZ.map (eqToHom (aL_obj_fst z))).snd :=
        eT.hom.naturality (eqToHom (aL_obj_fst z))
      have hT_inv_hom : eT_inv (aL.obj z).fst ≫ eT_hom (aL.obj z).fst = 𝟙 _ :=
        eT.inv_hom_id_app (aL.obj z).fst
      have hR_inv_hom : eR_inv (uD.obj z) ≫ eR_hom (uD.obj z) = 𝟙 _ :=
        eR.inv_hom_id_app (uD.obj z)
      have hD : inclT.map (αD_hom z) =
          inclT.map (qT.map (eqToHom (aL_obj_fst z))) ≫ eT_hom (rJf.obj z) ≫
            (cell_hom z).snd ≫ eC_hom (ιJf.obj z) ≫ rA.map (eqToHom (schEqF (ιJf.obj z))) ≫
            rA.map (fromSpec.map (eqToHom (uD_obj z).symm)) ≫ eR_inv (uD.obj z) :=
        hCommD_comp z
      rw [hD, ← Category.assoc (inclT.map (qT.map _)), hTnat]
      simp only [Category.assoc]
      rw [← Category.assoc (eT_inv _), hT_inv_hom, Category.id_comp, hR_inv_hom, Category.comp_id]
    have hmid :
        p.map (cell_inv z).fst ≫ p.map (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst ≫
          (inclZ.obj (aL.obj z).fst).iso.hom ≫ g.map (inclZ.map (eqToHom (aL_obj_fst z))).snd ≫
          g.map (cell_hom z).snd = (rC.obj (fib.obj (ιJf.obj z))).iso.hom := by
      have hw1 : p.map (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst ≫
          (inclZ.obj (aL.obj z).fst).iso.hom =
          (inclZ.obj (rJf.obj z)).iso.hom ≫ g.map (inclZ.map (eqToHom (aL_obj_fst z).symm)).snd :=
        (inclZ.map (eqToHom (aL_obj_fst z).symm)).w
      have hw2 : p.map (cell_inv z).fst ≫ (inclZ.obj (rJf.obj z)).iso.hom =
          (rC.obj (fib.obj (ιJf.obj z))).iso.hom ≫ g.map (cell_inv z).snd :=
        (cell_inv z).w
      have hzg : (inclZ.map (eqToHom (aL_obj_fst z).symm)).snd ≫
          (inclZ.map (eqToHom (aL_obj_fst z))).snd = 𝟙 _ := by
        have hi : inclZ.map (eqToHom (aL_obj_fst z).symm) ≫ inclZ.map (eqToHom (aL_obj_fst z)) = 𝟙 _ := by
          rw [← inclZ.map_comp, eqToHom_trans, eqToHom_refl, inclZ.map_id]
        exact congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hi
      have hcg : (cell_inv z).snd ≫ (cell_hom z).snd = 𝟙 _ :=
        congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd (eCellJf.inv_hom_id_app z)
      rw [← Category.assoc (p.map (inclZ.map _).fst), hw1, Category.assoc,
        ← Category.assoc (g.map (inclZ.map _).snd), ← g.map_comp, hzg, g.map_id, Category.id_comp,
        ← Category.assoc (p.map (cell_inv z).fst), hw2, Category.assoc,
        ← g.map_comp, hcg, g.map_id, Category.comp_id]
    have hQnat : inclV.map (q.map (aH.map (eqToHom (aL_obj_snd z)))) ≫
        eQ_hom (aH.obj (topS.obj (ιJf.obj z))) =
        eQ_hom (aH.obj (aL.obj z).snd) ≫ p.map (inclW.map (aH.map (eqToHom (aL_obj_snd z)))) :=
      eQ.hom.naturality (aH.map (eqToHom (aL_obj_snd z)))
    have hAnat : g.map (rA.map (fromSpec.map (eqToHom (uD_obj z).symm))) ≫
        eA_hom (fromSpec.obj (uD.obj z)) =
        eA_hom (fromSpec.obj (toSpec.obj (ιJf.obj z))) ≫
        inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj z).symm))) :=
      eA.hom.naturality (fromSpec.map (eqToHom (uD_obj z).symm))
    have hW_p : p.map (inclW.map (aL.obj z).iso.inv) ≫ p.map (eX_hom (aL.obj z).fst) =
        p.map (inclW.map (aH.map (eqToHom (aL_obj_snd z)))) ≫ p.map (eF_inv (ιJf.obj z)) ≫
        p.map (cell_inv z).fst ≫ p.map (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst := by
      rw [← p.map_comp, hW_inv, p.map_comp, p.map_comp, p.map_comp]
    have hT_g : g.map (eT_inv (aL.obj z).fst) ≫ g.map (inclT.map (αD_hom z)) ≫
          g.map (eR_hom (uD.obj z)) =
        g.map (inclZ.map (eqToHom (aL_obj_fst z))).snd ≫ g.map (cell_hom z).snd ≫
        g.map (eC_hom (ιJf.obj z)) ≫ g.map (rA.map (eqToHom (schEqF (ιJf.obj z)))) ≫
        g.map (rA.map (fromSpec.map (eqToHom (uD_obj z).symm))) := by
      rw [← g.map_comp, ← g.map_comp, hT_part, g.map_comp, g.map_comp,
        g.map_comp, g.map_comp]
    have hM : inclV.map (sIso (ιJf.obj z)) =
        eQ_hom (aH.obj (topS.obj (ιJf.obj z))) ≫
        p.map (eF_inv (ιJf.obj z)) ≫
        (rC.obj (fib.obj (ιJf.obj z))).iso.hom ≫
        g.map (eC_hom (ιJf.obj z)) ≫
        g.map (rA.map (eqToHom (schEqF (ιJf.obj z)))) ≫
        eA_hom (fromSpec.obj (toSpec.obj (ιJf.obj z))) :=
      hCohMaster (ιJf.obj z)
    calc eY (G.obj z)
        = eQ_hom (aH.obj (aL.obj z).snd) ≫
          (p.map (inclW.map (aL.obj z).iso.inv) ≫ p.map (eX_hom (aL.obj z).fst)) ≫
          (inclZ.obj (aL.obj z).fst).iso.hom ≫
          (g.map (eT_inv (aL.obj z).fst) ≫ g.map (inclT.map (αD_hom z)) ≫
            g.map (eR_hom (uD.obj z))) ≫
          eA_hom (fromSpec.obj (uD.obj z)) := by
            dsimp only [eY, G, Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison]
            simp only [Category.assoc]
            rfl
      _ = (eQ_hom (aH.obj (aL.obj z).snd) ≫
            p.map (inclW.map (aH.map (eqToHom (aL_obj_snd z))))) ≫
          p.map (eF_inv (ιJf.obj z)) ≫
          (p.map (cell_inv z).fst ≫ p.map (inclZ.map (eqToHom (aL_obj_fst z).symm)).fst ≫
            (inclZ.obj (aL.obj z).fst).iso.hom ≫ g.map (inclZ.map (eqToHom (aL_obj_fst z))).snd ≫
            g.map (cell_hom z).snd) ≫
          g.map (eC_hom (ιJf.obj z)) ≫ g.map (rA.map (eqToHom (schEqF (ιJf.obj z)))) ≫
          (g.map (rA.map (fromSpec.map (eqToHom (uD_obj z).symm))) ≫
            eA_hom (fromSpec.obj (uD.obj z))) := by
            rw [hW_p, hT_g]
            simp only [Category.assoc]
      _ = inclV.map (q.map (aH.map (eqToHom (aL_obj_snd z)))) ≫
          (eQ_hom (aH.obj (topS.obj (ιJf.obj z))) ≫
            p.map (eF_inv (ιJf.obj z)) ≫
            (rC.obj (fib.obj (ιJf.obj z))).iso.hom ≫
            g.map (eC_hom (ιJf.obj z)) ≫
            g.map (rA.map (eqToHom (schEqF (ιJf.obj z)))) ≫
            eA_hom (fromSpec.obj (toSpec.obj (ιJf.obj z)))) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj z).symm))) := by
            rw [← hQnat, hmid, hAnat]
            simp only [Category.assoc]
      _ = inclV.map (q.map (aH.map (eqToHom (aL_obj_snd z)))) ≫
          inclV.map (sIso (ιJf.obj z)) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj z).symm))) := by
            rw [← hM]
  refine ⟨fun {x y} m => ?_⟩
  have hs : uD.obj x = uD.obj y := hS_eqOfHom m.snd
  have hh : (aL.obj x).snd = (aL.obj y).snd := hH_eqOfHom m.fst.snd
  have h1 : topS.obj (ιJf.obj x) = topS.obj (ιJf.obj y) := by
    rw [← aL_obj_snd, ← aL_obj_snd]
    exact hh
  have h2 : toSpec.obj (ιJf.obj x) = toSpec.obj (ιJf.obj y) := by
    rw [← uD_obj, ← uD_obj]
    exact hs
  have hVcompat : q.map (aH.map (eqToHom h1)) ≫ sIso (ιJf.obj y) =
      sIso (ιJf.obj x) ≫ φaV.map (fromSpec.map (eqToHom h2)) := by
    have := hinclV
    apply inclV.map_injective
    rw [inclV.map_comp, inclV.map_comp]
    have hnat : inclV.map (q.map (aH.map m.fst.snd)) ≫ eY (G.obj y) =
        eY (G.obj x) ≫ inclV.map (φaV.map (fromSpec.map m.snd)) := eY_nat m
    rw [eY_obj x, eY_obj y] at hnat
    have hleft_eq :
        q.map (aH.map (eqToHom (aL_obj_snd x).symm)) ≫
        q.map (aH.map m.fst.snd) ≫
        q.map (aH.map (eqToHom (aL_obj_snd y))) =
        q.map (aH.map (eqToHom h1)) := by
      rw [← q.map_comp, ← aH.map_comp, ← q.map_comp, ← aH.map_comp]
      congr 2
      exact hH_homSub _ _
    have hright_eq :
        φaV.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫
        φaV.map (fromSpec.map m.snd) ≫
        φaV.map (fromSpec.map (eqToHom (uD_obj y))) =
        φaV.map (fromSpec.map (eqToHom h2)) := by
      rw [← φaV.map_comp, ← fromSpec.map_comp, ← φaV.map_comp, ← fromSpec.map_comp]
      congr 2
      exact hS_homSub _ _
    have hnat2 := congrArg (fun k =>
      inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm))) ≫
      k ≫
      inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y))))) hnat
    have hL :
        inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm))) ≫
        (inclV.map (q.map (aH.map m.fst.snd)) ≫
          inclV.map (q.map (aH.map (eqToHom (aL_obj_snd y)))) ≫
          inclV.map (sIso (ιJf.obj y)) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y).symm)))) ≫
        inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y)))) =
        inclV.map (q.map (aH.map (eqToHom h1))) ≫ inclV.map (sIso (ιJf.obj y)) := by
      simp only [Category.assoc]
      have hcancelR :
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y).symm))) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y)))) = 𝟙 _ := by
        rw [← inclV.map_comp, ← φaV.map_comp, ← fromSpec.map_comp, eqToHom_trans, eqToHom_refl,
          fromSpec.map_id, φaV.map_id, inclV.map_id]
      rw [hcancelR, Category.comp_id]
      rw [← Category.assoc (inclV.map (q.map (aH.map m.fst.snd))),
        ← Category.assoc (inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm)))),
        ← inclV.map_comp, ← inclV.map_comp, hleft_eq]
    have hR :
        inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm))) ≫
        ((inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x)))) ≫
          inclV.map (sIso (ιJf.obj x)) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj x).symm)))) ≫
          inclV.map (φaV.map (fromSpec.map m.snd))) ≫
        inclV.map (φaV.map (fromSpec.map (eqToHom (uD_obj y)))) =
        inclV.map (sIso (ιJf.obj x)) ≫ inclV.map (φaV.map (fromSpec.map (eqToHom h2))) := by
      simp only [Category.assoc]
      have hcancelL :
          inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm))) ≫
          inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x)))) = 𝟙 _ := by
        rw [← inclV.map_comp, ← q.map_comp, ← aH.map_comp, eqToHom_trans, eqToHom_refl,
          aH.map_id, q.map_id, inclV.map_id]
      rw [← Category.assoc (inclV.map (q.map (aH.map (eqToHom (aL_obj_snd x).symm)))),
        hcancelL, Category.id_comp, ← inclV.map_comp, ← inclV.map_comp, hright_eq]
    rw [← hL, ← hR]
    exact hnat2
  have hv : ιJf.obj x = ιJf.obj y := by
    obtain ⟨u⟩ := hS_full (ιJf.obj x) (ιJf.obj y) (eqToHom h1) (eqToHom h2) hVcompat
    exact hF_eqOfHom u
  have hxy : x = y := hιJf_inj hv
  subst y
  have hzW : fZ.map m.fst.fst = 𝟙 _ := by
    have hw := m.fst.w
    rw [hH_homSub m.fst.snd (𝟙 _), aH.map_id, Category.comp_id] at hw
    apply (cancel_mono (aL.obj x).iso.hom).1
    exact hw.trans (Category.id_comp _).symm
  have hzT : qT.map m.fst.fst = 𝟙 _ := by
    have hm_snd : m.snd = 𝟙 (uD.obj x) := hS_homSub _ _
    have hw : qT.map m.fst.fst ≫ αD_hom x = αD_hom x ≫ rT.map m.snd := m.w
    rw [hm_snd, rT.map_id, Category.comp_id] at hw
    apply (cancel_mono (αD.app x).hom).1
    exact hw.trans (Category.id_comp _).symm
  have hzid : m.fst.fst = 𝟙 (aL.obj x).fst :=
    atlasZPartHChartJfJointIdentity p g inclZ fZ qT inclW inclT eX eT hinclZ m.fst.fst hzW hzT
  refine ⟨𝟙 x, ?_⟩
  apply CategoryTheory.Limits.CategoricalPullback.Hom.ext
  · apply CategoryTheory.Limits.CategoricalPullback.Hom.ext
    · change (aL.map (𝟙 x)).fst = m.fst.fst
      rw [aL.map_id]
      exact hzid.symm
    · exact hH_homSub _ _
  · exact hS_homSub _ _

/-- Abstract essential surjectivity of the square comparison at a test scheme, stated purely on
plain categories. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfAbstractEssSurj
    {J F C A H S Z W T V X Y Y' : Type*}
    [Category J] [Category F] [Category C] [Category A] [Category H] [Category S]
    [Category Z] [Category W] [Category T] [Category V] [Category X] [Category Y] [Category Y']
    (p : X ⥤ Y) (g : Y' ⥤ Y)
    (inclW : W ⥤ X) (inclV : V ⥤ Y) (inclT : T ⥤ Y')
    (inclZ : Z ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (fZ : Z ⥤ W) (qT : Z ⥤ T) (q : W ⥤ V)
    (aH : H ⥤ W) (rT : S ⥤ T) (rA : A ⥤ Y')
    (rJf : J ⥤ Z) (ιJf : J ⥤ F) (fib : F ⥤ C)
    (rC : C ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (topS : F ⥤ H) (toSpec : F ⥤ S) (fromSpec : S ⥤ A) (f : C ⥤ A) (φaV : A ⥤ V)
    (aL : J ⥤ CategoryTheory.Limits.CategoricalPullback fZ aH)
    (uD : J ⥤ S)
    (αD : aL ⋙ (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) ≅ uD ⋙ rT)
    (sIso : ∀ v : F, q.obj (aH.obj (topS.obj v)) ⟶ φaV.obj (fromSpec.obj (toSpec.obj v)))
    (compJ : J ⥤ CategoryTheory.Limits.CategoricalPullback inclZ (fib ⋙ rC))
    (hinclW : inclW.Faithful) (hinclT : inclT.Faithful) (hinclV : inclV.FullyFaithful)
    (hS_essSurj : ∀ (h : H) (s : S) (e : q.obj (aH.obj h) ≅ φaV.obj (fromSpec.obj s)),
      ∃ (v : F) (eh : topS.obj v ≅ h) (es : toSpec.obj v ≅ s),
        q.map (aH.map eh.hom) ≫ e.hom = sIso v ≫ φaV.map (fromSpec.map es.hom))
    (hcompJ : compJ.IsEquivalence)
    (hF_eqOfHom : ∀ {u v : F}, (u ⟶ v) → u = v)
    (hF_homSub : ∀ {u v : F} (a b : u ⟶ v), a = b)
    (hH_eqOfHom : ∀ {u v : H}, (u ⟶ v) → u = v)
    (hH_homSub : ∀ {u v : H} (a b : u ⟶ v), a = b)
    (hS_eqOfHom : ∀ {u v : S}, (u ⟶ v) → u = v)
    (hS_homSub : ∀ {u v : S} (a b : u ⟶ v), a = b)
    (schEqF : ∀ v : F, f.obj (fib.obj v) = fromSpec.obj (toSpec.obj v))
    (aL_obj_fst : ∀ x : J, (aL.obj x).fst = rJf.obj x)
    (aL_obj_snd : ∀ x : J, (aL.obj x).snd = topS.obj (ιJf.obj x))
    (uD_obj : ∀ x : J, uD.obj x = toSpec.obj (ιJf.obj x))
    (compJ_obj_fst : ∀ x : J, (compJ.obj x).fst = rJf.obj x)
    (compJ_obj_snd : ∀ x : J, (compJ.obj x).snd = ιJf.obj x)
    (eQ : q ⋙ inclV ≅ inclW ⋙ p)
    (eX : fZ ⋙ inclW ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g)
    (eT : qT ⋙ inclT ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g)
    (eR : rT ⋙ inclT ≅ fromSpec ⋙ rA)
    (eA : rA ⋙ g ≅ φaV ⋙ inclV)
    (eF : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g ≅ topS ⋙ aH ⋙ inclW)
    (eC : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g ≅ (fib ⋙ f) ⋙ rA)
    (eCellJf : rJf ⋙ inclZ ≅ ιJf ⋙ (fib ⋙ rC))
    (compJ_obj_iso_hom : ∀ x : J,
      (compJ.obj x).iso.hom =
        inclZ.map (eqToHom (compJ_obj_fst x)) ≫
        eCellJf.hom.app x ≫
        (fib ⋙ rC).map (eqToHom (compJ_obj_snd x).symm))
    (hCohMaster : ∀ v : F,
      inclV.map (sIso v) =
        eQ.hom.app (aH.obj (topS.obj v)) ≫
        p.map (eF.inv.app v) ≫
        ((fib ⋙ rC).obj v).iso.hom ≫
        g.map (eC.hom.app v) ≫
        g.map (rA.map (eqToHom (schEqF v))) ≫
        eA.hom.app (fromSpec.obj (toSpec.obj v)))
    (hIsoW_comp : ∀ x : J,
      inclW.map (aL.obj x).iso.hom =
        inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫
        eX.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).fst ≫
        eF.hom.app (ιJf.obj x) ≫
        inclW.map (aH.map (eqToHom (aL_obj_snd x).symm)))
    (hCommD_comp : ∀ x : J,
      inclT.map (αD.hom.app x) =
        inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫
        eT.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).snd ≫
        eC.hom.app (ιJf.obj x) ≫
        rA.map (eqToHom (schEqF (ιJf.obj x))) ≫
        rA.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫
        eR.inv.app (uD.obj x)) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison aL uD
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) rT αD).EssSurj := by
  have := hcompJ
  let eQ_hom (w : W) : inclV.obj (q.obj w) ⟶ p.obj (inclW.obj w) := eQ.hom.app w
  let eX_hom (z : Z) : inclW.obj (fZ.obj z) ⟶ (inclZ.obj z).fst := eX.hom.app z
  let eX_inv (z : Z) : (inclZ.obj z).fst ⟶ inclW.obj (fZ.obj z) := eX.inv.app z
  let eT_hom (z : Z) : inclT.obj (qT.obj z) ⟶ (inclZ.obj z).snd := eT.hom.app z
  let eT_inv (z : Z) : (inclZ.obj z).snd ⟶ inclT.obj (qT.obj z) := eT.inv.app z
  let eR_hom (s : S) : inclT.obj (rT.obj s) ⟶ rA.obj (fromSpec.obj s) := eR.hom.app s
  let eR_inv (s : S) : rA.obj (fromSpec.obj s) ⟶ inclT.obj (rT.obj s) := eR.inv.app s
  let eA_hom (a : A) : g.obj (rA.obj a) ⟶ inclV.obj (φaV.obj a) := eA.hom.app a
  let eF_hom (v : F) : (rC.obj (fib.obj v)).fst ⟶ inclW.obj (aH.obj (topS.obj v)) := eF.hom.app v
  let eF_inv (v : F) : inclW.obj (aH.obj (topS.obj v)) ⟶ (rC.obj (fib.obj v)).fst := eF.inv.app v
  let eC_hom (v : F) : (rC.obj (fib.obj v)).snd ⟶ rA.obj (f.obj (fib.obj v)) := eC.hom.app v
  let eC_inv (v : F) : rA.obj (f.obj (fib.obj v)) ⟶ (rC.obj (fib.obj v)).snd := eC.inv.app v
  let cell_hom (x : J) : inclZ.obj (rJf.obj x) ⟶ rC.obj (fib.obj (ιJf.obj x)) := eCellJf.hom.app x
  let αD_hom (x : J) : qT.obj (aL.obj x).fst ⟶ rT.obj (uD.obj x) := αD.hom.app x
  refine ⟨fun w => ?_⟩
  let z := w.fst.fst
  let h := w.fst.snd
  let s := w.snd
  let w_iso_hom : qT.obj z ⟶ rT.obj s := w.iso.hom
  let eY : inclV.obj ((aH ⋙ q).obj h) ≅ inclV.obj ((fromSpec ⋙ φaV).obj s) :=
    eQ.app (aH.obj h) ≪≫
    p.mapIso (inclW.mapIso w.fst.iso.symm) ≪≫
    p.mapIso (eX.app z) ≪≫
    (inclZ.obj z).iso ≪≫
    g.mapIso (eT.app z).symm ≪≫
    g.mapIso (inclT.mapIso w.iso) ≪≫
    g.mapIso (eR.app s) ≪≫
    eA.app (fromSpec.obj s)
  have eY_hom_eq : eY.hom =
      eQ_hom (aH.obj h) ≫
      p.map (inclW.map w.fst.iso.inv) ≫
      p.map (eX_hom z) ≫
      (inclZ.obj z).iso.hom ≫
      g.map (eT_inv z) ≫
      g.map (inclT.map w_iso_hom) ≫
      g.map (eR_hom s) ≫
      eA_hom (fromSpec.obj s) := rfl
  let eV : q.obj (aH.obj h) ≅ φaV.obj (fromSpec.obj s) := hinclV.preimageIso eY
  obtain ⟨v, eh_iso, es_iso, hev_raw⟩ := hS_essSurj h s eV
  have eh : topS.obj v = h := hH_eqOfHom eh_iso.hom
  have es : toSpec.obj v = s := hS_eqOfHom es_iso.hom
  let eFirst : (inclZ.obj z).fst ≅ (rC.obj (fib.obj v)).fst :=
    (eX.app z).symm ≪≫
    inclW.mapIso w.fst.iso ≪≫
    inclW.mapIso (aH.mapIso (eqToIso eh.symm)) ≪≫
    (eF.app v).symm
  have eFirst_hom_eq : eFirst.hom =
      eX_inv z ≫ inclW.map w.fst.iso.hom ≫ inclW.map (aH.map (eqToHom eh.symm)) ≫ eF_inv v := rfl
  let eSecond : (inclZ.obj z).snd ≅ (rC.obj (fib.obj v)).snd :=
    (eT.app z).symm ≪≫
    inclT.mapIso w.iso ≪≫
    eR.app s ≪≫
    rA.mapIso (fromSpec.mapIso (eqToIso es.symm)) ≪≫
    rA.mapIso (eqToIso (schEqF v).symm) ≪≫
    (eC.app v).symm
  have eSecond_hom_eq : eSecond.hom =
      eT_inv z ≫ inclT.map w_iso_hom ≫ eR_hom s ≫
        rA.map (fromSpec.map (eqToHom es.symm)) ≫ rA.map (eqToHom (schEqF v).symm) ≫ eC_inv v := rfl
  have hXcompat : p.map eFirst.hom ≫ (rC.obj (fib.obj v)).iso.hom =
      (inclZ.obj z).iso.hom ≫ g.map eSecond.hom := by
    have hev := congrArg inclV.map hev_raw
    rw [inclV.map_comp, inclV.map_comp] at hev
    have hev_fst : eh_iso.hom = eqToHom eh := hH_homSub _ _
    have hev_snd : es_iso.hom = eqToHom es := hS_homSub _ _
    have hVpre : inclV.map eV.hom = eY.hom := hinclV.map_preimage eY.hom
    have hM : inclV.map (sIso v) =
        eQ_hom (aH.obj (topS.obj v)) ≫
        p.map (eF_inv v) ≫
        (rC.obj (fib.obj v)).iso.hom ≫
        g.map (eC_hom v) ≫
        g.map (rA.map (eqToHom (schEqF v))) ≫
        eA_hom (fromSpec.obj (toSpec.obj v)) :=
      hCohMaster v
    rw [hev_fst, hev_snd, hVpre, hM] at hev
    have hstep :
        inclV.map (q.map (aH.map (eqToHom eh))) ≫ eY.hom =
          eQ_hom (aH.obj (topS.obj v)) ≫ p.map (eF_inv v) ≫
          (rC.obj (fib.obj v)).iso.hom ≫ g.map (eC_hom v) ≫
          g.map (rA.map (eqToHom (schEqF v))) ≫ eA_hom (fromSpec.obj (toSpec.obj v)) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom es))) := by
      simpa only [Category.assoc] using hev
    have hQnat : inclV.map (q.map (aH.map (eqToHom eh))) ≫ eQ_hom (aH.obj h) =
        eQ_hom (aH.obj (topS.obj v)) ≫ p.map (inclW.map (aH.map (eqToHom eh))) :=
      eQ.hom.naturality (aH.map (eqToHom eh))
    have hAnat : g.map (rA.map (fromSpec.map (eqToHom es))) ≫ eA_hom (fromSpec.obj s) =
        eA_hom (fromSpec.obj (toSpec.obj v)) ≫ inclV.map (φaV.map (fromSpec.map (eqToHom es))) :=
      eA.hom.naturality (fromSpec.map (eqToHom es))
    rw [eY_hom_eq, ← Category.assoc (inclV.map _), hQnat, Category.assoc] at hstep
    have hstep2 :
        p.map (inclW.map (aH.map (eqToHom eh))) ≫ p.map (inclW.map w.fst.iso.inv) ≫
          p.map (eX_hom z) ≫ (inclZ.obj z).iso.hom ≫ g.map (eT_inv z) ≫
          g.map (inclT.map w_iso_hom) ≫ g.map (eR_hom s) ≫ eA_hom (fromSpec.obj s) =
        p.map (eF_inv v) ≫ (rC.obj (fib.obj v)).iso.hom ≫ g.map (eC_hom v) ≫
          g.map (rA.map (eqToHom (schEqF v))) ≫ eA_hom (fromSpec.obj (toSpec.obj v)) ≫
          inclV.map (φaV.map (fromSpec.map (eqToHom es))) :=
      (cancel_epi (eQ.app (aH.obj (topS.obj v))).hom).1 hstep
    rw [← hAnat] at hstep2
    have hstep3 :
        p.map (inclW.map (aH.map (eqToHom eh))) ≫ p.map (inclW.map w.fst.iso.inv) ≫
          p.map (eX_hom z) ≫ (inclZ.obj z).iso.hom ≫ g.map (eT_inv z) ≫
          g.map (inclT.map w_iso_hom) ≫ g.map (eR_hom s) =
        p.map (eF_inv v) ≫ (rC.obj (fib.obj v)).iso.hom ≫ g.map (eC_hom v) ≫
          g.map (rA.map (eqToHom (schEqF v))) ≫ g.map (rA.map (fromSpec.map (eqToHom es))) := by
      haveI : Mono (eA_hom (fromSpec.obj s)) := inferInstanceAs (Mono (eA.app (fromSpec.obj s)).hom)
      apply (cancel_mono (eA_hom (fromSpec.obj s))).1
      simpa only [Category.assoc] using hstep2
    have hP_cancel :
        (p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
            p.map (inclW.map (aH.map (eqToHom eh.symm)))) ≫
        (p.map (inclW.map (aH.map (eqToHom eh))) ≫ p.map (inclW.map w.fst.iso.inv) ≫
            p.map (eX_hom z)) = 𝟙 _ := by
      have hX_inv_hom : eX_inv z ≫ eX_hom z = 𝟙 _ := eX.inv_hom_id_app z
      simp only [Category.assoc]
      rw [← Category.assoc (p.map (inclW.map (aH.map (eqToHom eh.symm)))),
        ← p.map_comp, ← inclW.map_comp, ← aH.map_comp, eqToHom_trans, eqToHom_refl,
        aH.map_id, inclW.map_id, p.map_id, Category.id_comp,
        ← Category.assoc (p.map (inclW.map w.fst.iso.hom)),
        ← p.map_comp, ← inclW.map_comp, Iso.hom_inv_id, inclW.map_id, p.map_id,
        Category.id_comp, ← p.map_comp, hX_inv_hom, p.map_id]
    have hG_cancel :
        (g.map (eC_hom v) ≫ g.map (rA.map (eqToHom (schEqF v))) ≫
            g.map (rA.map (fromSpec.map (eqToHom es)))) ≫
        (g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫ g.map (rA.map (eqToHom (schEqF v).symm)) ≫
            g.map (eC_inv v)) = 𝟙 _ := by
      have hC_hom_inv : eC_hom v ≫ eC_inv v = 𝟙 _ := eC.hom_inv_id_app v
      simp only [Category.assoc]
      rw [← Category.assoc (g.map (rA.map (fromSpec.map (eqToHom es)))),
        ← g.map_comp, ← rA.map_comp, ← fromSpec.map_comp, eqToHom_trans, eqToHom_refl,
        fromSpec.map_id, rA.map_id, g.map_id, Category.id_comp,
        ← Category.assoc (g.map (rA.map (eqToHom (schEqF v)))),
        ← g.map_comp, ← rA.map_comp, eqToHom_trans, eqToHom_refl, rA.map_id, g.map_id,
        Category.id_comp, ← g.map_comp, hC_hom_inv, g.map_id]
    have hcongr := congrArg (fun k =>
      (p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
        p.map (inclW.map (aH.map (eqToHom eh.symm)))) ≫
      k ≫
      (g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫ g.map (rA.map (eqToHom (schEqF v).symm)) ≫
        g.map (eC_inv v))) hstep3
    have hLHS :
        (p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
          p.map (inclW.map (aH.map (eqToHom eh.symm)))) ≫
        (p.map (inclW.map (aH.map (eqToHom eh))) ≫ p.map (inclW.map w.fst.iso.inv) ≫
          p.map (eX_hom z) ≫ (inclZ.obj z).iso.hom ≫ g.map (eT_inv z) ≫
          g.map (inclT.map w_iso_hom) ≫ g.map (eR_hom s)) ≫
        (g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫ g.map (rA.map (eqToHom (schEqF v).symm)) ≫
          g.map (eC_inv v)) =
        (inclZ.obj z).iso.hom ≫ g.map eSecond.hom := by
      calc _ = ((p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
                p.map (inclW.map (aH.map (eqToHom eh.symm)))) ≫
              (p.map (inclW.map (aH.map (eqToHom eh))) ≫ p.map (inclW.map w.fst.iso.inv) ≫
                p.map (eX_hom z))) ≫
              (inclZ.obj z).iso.hom ≫
              (g.map (eT_inv z) ≫ g.map (inclT.map w_iso_hom) ≫ g.map (eR_hom s) ≫
                g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫
                g.map (rA.map (eqToHom (schEqF v).symm)) ≫ g.map (eC_inv v)) := by
            simp only [Category.assoc]
        _ = (inclZ.obj z).iso.hom ≫ g.map eSecond.hom := by
            rw [hP_cancel, Category.id_comp, eSecond_hom_eq]
            simp only [g.map_comp, Category.assoc]
    have hRHS :
        (p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
          p.map (inclW.map (aH.map (eqToHom eh.symm)))) ≫
        (p.map (eF_inv v) ≫ (rC.obj (fib.obj v)).iso.hom ≫ g.map (eC_hom v) ≫
          g.map (rA.map (eqToHom (schEqF v))) ≫ g.map (rA.map (fromSpec.map (eqToHom es)))) ≫
        (g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫ g.map (rA.map (eqToHom (schEqF v).symm)) ≫
          g.map (eC_inv v)) =
        p.map eFirst.hom ≫ (rC.obj (fib.obj v)).iso.hom := by
      calc _ = (p.map (eX_inv z) ≫ p.map (inclW.map w.fst.iso.hom) ≫
                p.map (inclW.map (aH.map (eqToHom eh.symm))) ≫ p.map (eF_inv v)) ≫
              (rC.obj (fib.obj v)).iso.hom ≫
              ((g.map (eC_hom v) ≫ g.map (rA.map (eqToHom (schEqF v))) ≫
                g.map (rA.map (fromSpec.map (eqToHom es)))) ≫
              (g.map (rA.map (fromSpec.map (eqToHom es.symm))) ≫
                g.map (rA.map (eqToHom (schEqF v).symm)) ≫ g.map (eC_inv v))) := by
            simp only [Category.assoc]
        _ = p.map eFirst.hom ≫ (rC.obj (fib.obj v)).iso.hom := by
            rw [hG_cancel, Category.comp_id, eFirst_hom_eq]
            simp only [p.map_comp, Category.assoc]
    exact hRHS.symm.trans (hcongr.symm.trans hLHS)
  let eXiso : inclZ.obj z ≅ (fib ⋙ rC).obj v :=
    CategoryTheory.Limits.CategoricalPullback.mkIso eFirst eSecond hXcompat
  let wJ : CategoryTheory.Limits.CategoricalPullback inclZ (fib ⋙ rC) := ⟨z, v, eXiso⟩
  let x := compJ.objPreimage wJ
  let ex : compJ.obj x ≅ wJ := compJ.objObjPreimageIso wJ
  have ej : ιJf.obj x = v := by
    have e := ex.hom.snd
    rw [compJ_obj_snd] at e
    exact hF_eqOfHom e
  have hH : (aL.obj x).snd = h := by
    rw [aL_obj_snd, ej, eh]
  have hu : uD.obj x = s := by
    rw [uD_obj, ej, es]
  let ez : (aL.obj x).fst ≅ z :=
    eqToIso (aL_obj_fst x) ≪≫ eqToIso (compJ_obj_fst x).symm ≪≫
      (CategoryTheory.Limits.CategoricalPullback.π₁ inclZ (fib ⋙ rC)).mapIso ex
  have hex_snd : ex.hom.snd = eqToHom (compJ_obj_snd x) ≫ eqToHom ej := hF_homSub _ _
  have hex_w : inclZ.map ez.hom ≫ eXiso.hom =
      inclZ.map (eqToHom (aL_obj_fst x)) ≫ cell_hom x ≫ rC.map (fib.map (eqToHom ej)) := by
    have hw : inclZ.map ex.hom.fst ≫ eXiso.hom = (compJ.obj x).iso.hom ≫ (fib ⋙ rC).map ex.hom.snd :=
      ex.hom.w
    have hcompJ_iso : (compJ.obj x).iso.hom =
        inclZ.map (eqToHom (compJ_obj_fst x)) ≫ cell_hom x ≫
          rC.map (fib.map (eqToHom (compJ_obj_snd x).symm)) :=
      compJ_obj_iso_hom x
    have hez_eq : ez.hom = eqToHom (aL_obj_fst x) ≫ eqToHom (compJ_obj_fst x).symm ≫ ex.hom.fst := rfl
    rw [hez_eq, inclZ.map_comp, inclZ.map_comp, Category.assoc, Category.assoc, hw, hcompJ_iso,
      hex_snd]
    change inclZ.map (eqToHom (aL_obj_fst x)) ≫
      inclZ.map (eqToHom (compJ_obj_fst x).symm) ≫
      (inclZ.map (eqToHom (compJ_obj_fst x)) ≫ cell_hom x ≫
        rC.map (fib.map (eqToHom (compJ_obj_snd x).symm))) ≫
      rC.map (fib.map (eqToHom (compJ_obj_snd x) ≫ eqToHom ej)) = _
    simp only [Category.assoc, fib.map_comp, rC.map_comp]
    rw [← Category.assoc (inclZ.map (eqToHom (compJ_obj_fst x).symm)),
      ← inclZ.map_comp, eqToHom_trans, eqToHom_refl, inclZ.map_id, Category.id_comp,
      ← Category.assoc (rC.map (fib.map (eqToHom (compJ_obj_snd x).symm))),
      ← rC.map_comp, ← fib.map_comp, eqToHom_trans, eqToHom_refl, fib.map_id, rC.map_id,
      Category.id_comp]
  have hLcompat : fZ.map ez.hom ≫ w.fst.iso.hom = (aL.obj x).iso.hom ≫ aH.map (eqToHom hH) := by
    letI := hinclW
    apply inclW.map_injective
    rw [inclW.map_comp, inclW.map_comp]
    have hfst : (inclZ.map ez.hom).fst ≫ eFirst.hom =
        (inclZ.map (eqToHom (aL_obj_fst x))).fst ≫ (cell_hom x).fst ≫
          (rC.map (fib.map (eqToHom ej))).fst :=
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hex_w
    have hXnat_ez : inclW.map (fZ.map ez.hom) ≫ eX_hom z =
        eX_hom (aL.obj x).fst ≫ (inclZ.map ez.hom).fst := eX.hom.naturality ez.hom
    have hXnat_fst : inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫ eX_hom (rJf.obj x) =
        eX_hom (aL.obj x).fst ≫ (inclZ.map (eqToHom (aL_obj_fst x))).fst :=
      eX.hom.naturality (eqToHom (aL_obj_fst x))
    have hFnat : (rC.map (fib.map (eqToHom ej))).fst ≫ eF_hom v =
        eF_hom (ιJf.obj x) ≫ inclW.map (aH.map (topS.map (eqToHom ej))) :=
      eF.hom.naturality (eqToHom ej)
    have hX_hom_inv : eX_hom z ≫ eX_inv z = 𝟙 _ := eX.hom_inv_id_app z
    have hF_inv_hom : eF_inv v ≫ eF_hom v = 𝟙 _ := eF.inv_hom_id_app v
    have hstep :
        inclW.map (fZ.map ez.hom) ≫ inclW.map w.fst.iso.hom ≫
          inclW.map (aH.map (eqToHom eh.symm)) ≫ eF_inv v =
        inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫ eX_hom (rJf.obj x) ≫
          (cell_hom x).fst ≫ (rC.map (fib.map (eqToHom ej))).fst := by
      have h1 : eX_hom (aL.obj x).fst ≫ (inclZ.map ez.hom).fst ≫ eFirst.hom =
          inclW.map (fZ.map ez.hom) ≫ inclW.map w.fst.iso.hom ≫
            inclW.map (aH.map (eqToHom eh.symm)) ≫ eF_inv v := by
        rw [eFirst_hom_eq, ← Category.assoc (eX_hom _), ← hXnat_ez, Category.assoc,
          ← Category.assoc (eX_hom z), hX_hom_inv, Category.id_comp]
      have h2 : eX_hom (aL.obj x).fst ≫
            (inclZ.map (eqToHom (aL_obj_fst x))).fst ≫ (cell_hom x).fst ≫
            (rC.map (fib.map (eqToHom ej))).fst =
          inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫ eX_hom (rJf.obj x) ≫
            (cell_hom x).fst ≫ (rC.map (fib.map (eqToHom ej))).fst := by
        rw [← Category.assoc (eX_hom _), ← hXnat_fst, Category.assoc]
      exact h1.symm.trans ((congrArg (eX_hom (aL.obj x).fst ≫ ·) hfst).trans h2)
    have hpost := congrArg (· ≫ eF_hom v ≫ inclW.map (aH.map (eqToHom eh))) hstep
    have hL :
        (inclW.map (fZ.map ez.hom) ≫ inclW.map w.fst.iso.hom ≫
          inclW.map (aH.map (eqToHom eh.symm)) ≫ eF_inv v) ≫
        eF_hom v ≫ inclW.map (aH.map (eqToHom eh)) =
        inclW.map (fZ.map ez.hom) ≫ inclW.map w.fst.iso.hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (eF_inv v), hF_inv_hom, Category.id_comp,
        ← inclW.map_comp, ← aH.map_comp, eqToHom_trans, eqToHom_refl, aH.map_id,
        inclW.map_id, Category.comp_id]
    have hR :
        (inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫ eX_hom (rJf.obj x) ≫
          (cell_hom x).fst ≫ (rC.map (fib.map (eqToHom ej))).fst) ≫
        eF_hom v ≫ inclW.map (aH.map (eqToHom eh)) =
        inclW.map (aL.obj x).iso.hom ≫ inclW.map (aH.map (eqToHom hH)) := by
      have hW : inclW.map (aL.obj x).iso.hom =
          inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫ eX_hom (rJf.obj x) ≫
            (cell_hom x).fst ≫ eF_hom (ιJf.obj x) ≫
            inclW.map (aH.map (eqToHom (aL_obj_snd x).symm)) :=
        hIsoW_comp x
      rw [hW]
      simp only [Category.assoc]
      rw [← Category.assoc (rC.map (fib.map (eqToHom ej))).fst, hFnat, Category.assoc]
      congr 3
      rw [← inclW.map_comp, ← aH.map_comp, ← inclW.map_comp, ← aH.map_comp]
      exact congrArg (fun k => eF_hom (ιJf.obj x) ≫ inclW.map (aH.map k)) (hH_homSub _ _)
    exact hL.symm.trans (hpost.trans hR)
  let eL : aL.obj x ≅ w.fst :=
    CategoryTheory.Limits.CategoricalPullback.mkIso ez (eqToIso hH) hLcompat
  have hDcompat : (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT).map eL.hom ≫ w.iso.hom =
      αD.hom.app x ≫ rT.map (eqToHom hu) := by
    letI := hinclT
    apply inclT.map_injective
    change inclT.map (qT.map ez.hom ≫ w_iso_hom) = inclT.map (αD_hom x ≫ rT.map (eqToHom hu))
    rw [inclT.map_comp, inclT.map_comp]
    have hsnd : (inclZ.map ez.hom).snd ≫ eSecond.hom =
        (inclZ.map (eqToHom (aL_obj_fst x))).snd ≫ (cell_hom x).snd ≫
          (rC.map (fib.map (eqToHom ej))).snd :=
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hex_w
    have hTnat_ez : inclT.map (qT.map ez.hom) ≫ eT_hom z =
        eT_hom (aL.obj x).fst ≫ (inclZ.map ez.hom).snd := eT.hom.naturality ez.hom
    have hTnat_fst : inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫ eT_hom (rJf.obj x) =
        eT_hom (aL.obj x).fst ≫ (inclZ.map (eqToHom (aL_obj_fst x))).snd :=
      eT.hom.naturality (eqToHom (aL_obj_fst x))
    have hCnat : (rC.map (fib.map (eqToHom ej))).snd ≫ eC_hom v =
        eC_hom (ιJf.obj x) ≫ rA.map (f.map (fib.map (eqToHom ej))) :=
      eC.hom.naturality (eqToHom ej)
    have hRnat : rA.map (fromSpec.map (eqToHom hu)) ≫ eR_inv s =
        eR_inv (uD.obj x) ≫ inclT.map (rT.map (eqToHom hu)) :=
      eR.inv.naturality (eqToHom hu)
    have hT_hom_inv : eT_hom z ≫ eT_inv z = 𝟙 _ := eT.hom_inv_id_app z
    have hC_inv_hom : eC_inv v ≫ eC_hom v = 𝟙 _ := eC.inv_hom_id_app v
    have hR_hom_inv : eR_hom s ≫ eR_inv s = 𝟙 _ := eR.hom_inv_id_app s
    have hstep :
        inclT.map (qT.map ez.hom) ≫ inclT.map w_iso_hom ≫ eR_hom s ≫
          rA.map (fromSpec.map (eqToHom es.symm)) ≫ rA.map (eqToHom (schEqF v).symm) ≫
          eC_inv v =
        inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫ eT_hom (rJf.obj x) ≫
          (cell_hom x).snd ≫ (rC.map (fib.map (eqToHom ej))).snd := by
      have h1 : eT_hom (aL.obj x).fst ≫ (inclZ.map ez.hom).snd ≫ eSecond.hom =
          inclT.map (qT.map ez.hom) ≫ inclT.map w_iso_hom ≫ eR_hom s ≫
            rA.map (fromSpec.map (eqToHom es.symm)) ≫ rA.map (eqToHom (schEqF v).symm) ≫
            eC_inv v := by
        rw [eSecond_hom_eq, ← Category.assoc (eT_hom _), ← hTnat_ez, Category.assoc,
          ← Category.assoc (eT_hom z), hT_hom_inv, Category.id_comp]
      have h2 : eT_hom (aL.obj x).fst ≫
            (inclZ.map (eqToHom (aL_obj_fst x))).snd ≫ (cell_hom x).snd ≫
            (rC.map (fib.map (eqToHom ej))).snd =
          inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫ eT_hom (rJf.obj x) ≫
            (cell_hom x).snd ≫ (rC.map (fib.map (eqToHom ej))).snd := by
        rw [← Category.assoc (eT_hom _), ← hTnat_fst, Category.assoc]
      exact h1.symm.trans ((congrArg (eT_hom (aL.obj x).fst ≫ ·) hsnd).trans h2)
    have hpost := congrArg (· ≫ eC_hom v ≫ rA.map (eqToHom (schEqF v)) ≫
      rA.map (fromSpec.map (eqToHom es)) ≫ eR_inv s) hstep
    have hL :
        (inclT.map (qT.map ez.hom) ≫ inclT.map w_iso_hom ≫ eR_hom s ≫
          rA.map (fromSpec.map (eqToHom es.symm)) ≫ rA.map (eqToHom (schEqF v).symm) ≫
          eC_inv v) ≫
        eC_hom v ≫ rA.map (eqToHom (schEqF v)) ≫
          rA.map (fromSpec.map (eqToHom es)) ≫ eR_inv s =
        inclT.map (qT.map ez.hom) ≫ inclT.map w_iso_hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (eC_inv v), hC_inv_hom, Category.id_comp,
        ← Category.assoc (rA.map (eqToHom (schEqF v).symm)), ← rA.map_comp,
        eqToHom_trans, eqToHom_refl, rA.map_id, Category.id_comp,
        ← Category.assoc (rA.map (fromSpec.map (eqToHom es.symm))), ← rA.map_comp,
        ← fromSpec.map_comp, eqToHom_trans, eqToHom_refl, fromSpec.map_id, rA.map_id,
        Category.id_comp, hR_hom_inv, Category.comp_id]
    have hR :
        (inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫ eT_hom (rJf.obj x) ≫
          (cell_hom x).snd ≫ (rC.map (fib.map (eqToHom ej))).snd) ≫
        eC_hom v ≫ rA.map (eqToHom (schEqF v)) ≫
          rA.map (fromSpec.map (eqToHom es)) ≫ eR_inv s =
        inclT.map (αD_hom x) ≫ inclT.map (rT.map (eqToHom hu)) := by
      have hD : inclT.map (αD_hom x) =
          inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫ eT_hom (rJf.obj x) ≫
            (cell_hom x).snd ≫ eC_hom (ιJf.obj x) ≫ rA.map (eqToHom (schEqF (ιJf.obj x))) ≫
            rA.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫ eR_inv (uD.obj x) :=
        hCommD_comp x
      rw [hD]
      simp only [Category.assoc]
      rw [← Category.assoc (rC.map (fib.map (eqToHom ej))).snd, hCnat, Category.assoc]
      congr 3
      rw [← hRnat]
      congr 1
      have hsch_eq :
          rA.map (f.map (fib.map (eqToHom ej))) ≫ rA.map (eqToHom (schEqF v)) ≫
            rA.map (fromSpec.map (eqToHom es)) ≫ eR_inv s =
          rA.map (eqToHom (schEqF (ιJf.obj x))) ≫
            rA.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫
            rA.map (fromSpec.map (eqToHom hu)) ≫ eR_inv s := by
        simp only [← Category.assoc]
        congr 1
        simp only [eqToHom_map, eqToHom_trans]
      exact hsch_eq
    exact hL.symm.trans (hpost.trans hR)
  exact ⟨x, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso eL (eqToIso hu) hDcompat⟩⟩

/-- Plain-category assembly combining faithfulness, `atlasZPartHChartJfAbstractFull`, and
`atlasZPartHChartJfAbstractEssSurj` into an equivalence of the square comparison functor.
Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfAbstractEquiv
    {CX CY CY' CW CV CT CZ CH CSpec CA CF CC CJ : Type*}
    [Category CX] [Category CY] [Category CY']
    [Category CW] [Category CV] [Category CT] [Category CZ]
    [Category CH] [Category CSpec] [Category CA] [Category CF] [Category CC] [Category CJ]
    (p : CX ⥤ CY) (g : CY' ⥤ CY)
    (inclW : CW ⥤ CX) (inclV : CV ⥤ CY) (inclT : CT ⥤ CY')
    (inclZ : CZ ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (fZ : CZ ⥤ CW) (qT : CZ ⥤ CT) (q : CW ⥤ CV)
    (aH : CH ⥤ CW) (cT : CSpec ⥤ CT) (rA : CA ⥤ CY')
    (rJf : CJ ⥤ CZ) (ιJf : CJ ⥤ CF) (fib : CF ⥤ CC)
    (rC : CC ⥤ CategoryTheory.Limits.CategoricalPullback p g)
    (topS : CF ⥤ CH) (toSpec : CF ⥤ CSpec) (fromSpec : CSpec ⥤ CA)
    (f : CC ⥤ CA) (φaV : CA ⥤ CV)
    (aL : CJ ⥤ CategoryTheory.Limits.CategoricalPullback fZ aH)
    (uD : CJ ⥤ CSpec)
    (αD : aL ⋙ (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) ≅ uD ⋙ cT)
    (sIso : ∀ v : CF, q.obj (aH.obj (topS.obj v)) ⟶ φaV.obj (fromSpec.obj (toSpec.obj v)))
    (compJ : CJ ⥤ CategoryTheory.Limits.CategoricalPullback inclZ (fib ⋙ rC))
    (hinclZ : inclZ.Faithful) (hinclW : inclW.Faithful) (hinclT : inclT.Faithful)
    (hinclV : inclV.FullyFaithful)
    (hS_full : ∀ (v₁ v₂ : CF) (fh : topS.obj v₁ ⟶ topS.obj v₂) (fs : toSpec.obj v₁ ⟶ toSpec.obj v₂),
      q.map (aH.map fh) ≫ sIso v₂ = sIso v₁ ≫ φaV.map (fromSpec.map fs) → Nonempty (v₁ ⟶ v₂))
    (hS_essSurj : ∀ (h : CH) (s : CSpec) (e : q.obj (aH.obj h) ≅ φaV.obj (fromSpec.obj s)),
      ∃ (v : CF) (eh : topS.obj v ≅ h) (es : toSpec.obj v ≅ s),
        q.map (aH.map eh.hom) ≫ e.hom = sIso v ≫ φaV.map (fromSpec.map es.hom))
    (hcompJ : compJ.IsEquivalence)
    (homCJ : ∀ {x y : CJ} (u v : x ⟶ y), u = v)
    (eqCF : ∀ {x y : CF}, (x ⟶ y) → x = y) (homCF : ∀ {x y : CF} (u v : x ⟶ y), u = v)
    (eqCH : ∀ {x y : CH}, (x ⟶ y) → x = y) (homCH : ∀ {x y : CH} (u v : x ⟶ y), u = v)
    (eqCSpec : ∀ {x y : CSpec}, (x ⟶ y) → x = y) (homCSpec : ∀ {x y : CSpec} (u v : x ⟶ y), u = v)
    (hιJf_inj : ∀ {x y : CJ}, ιJf.obj x = ιJf.obj y → x = y)
    (schEqF : ∀ v : CF, f.obj (fib.obj v) = fromSpec.obj (toSpec.obj v))
    (aL_obj_fst : ∀ x : CJ, (aL.obj x).fst = rJf.obj x)
    (aL_obj_snd : ∀ x : CJ, (aL.obj x).snd = topS.obj (ιJf.obj x))
    (uD_obj : ∀ x : CJ, uD.obj x = toSpec.obj (ιJf.obj x))
    (compJ_obj_fst : ∀ x : CJ, (compJ.obj x).fst = rJf.obj x)
    (compJ_obj_snd : ∀ x : CJ, (compJ.obj x).snd = ιJf.obj x)
    (eQ : q ⋙ inclV ≅ inclW ⋙ p)
    (eX : fZ ⋙ inclW ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g)
    (eT : qT ⋙ inclT ≅ inclZ ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g)
    (eR : cT ⋙ inclT ≅ fromSpec ⋙ rA)
    (eA : rA ⋙ g ≅ φaV ⋙ inclV)
    (eF : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ p g ≅ topS ⋙ aH ⋙ inclW)
    (eC : (fib ⋙ rC) ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ p g ≅ (fib ⋙ f) ⋙ rA)
    (eCellJf : rJf ⋙ inclZ ≅ ιJf ⋙ (fib ⋙ rC))
    (compJ_obj_iso_hom : ∀ x : CJ,
      (compJ.obj x).iso.hom =
        inclZ.map (eqToHom (compJ_obj_fst x)) ≫
        eCellJf.hom.app x ≫
        (fib ⋙ rC).map (eqToHom (compJ_obj_snd x).symm))
    (hCohMaster : ∀ v : CF,
      inclV.map (sIso v) =
        eQ.hom.app (aH.obj (topS.obj v)) ≫
        p.map (eF.inv.app v) ≫
        ((fib ⋙ rC).obj v).iso.hom ≫
        g.map (eC.hom.app v) ≫
        g.map (rA.map (eqToHom (schEqF v))) ≫
        eA.hom.app (fromSpec.obj (toSpec.obj v)))
    (hIsoW_comp : ∀ x : CJ,
      inclW.map (aL.obj x).iso.hom =
        inclW.map (fZ.map (eqToHom (aL_obj_fst x))) ≫
        eX.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).fst ≫
        eF.hom.app (ιJf.obj x) ≫
        inclW.map (aH.map (eqToHom (aL_obj_snd x).symm)))
    (hCommD_comp : ∀ x : CJ,
      inclT.map (αD.hom.app x) =
        inclT.map (qT.map (eqToHom (aL_obj_fst x))) ≫
        eT.hom.app (rJf.obj x) ≫
        (eCellJf.hom.app x).snd ≫
        eC.hom.app (ιJf.obj x) ≫
        rA.map (eqToHom (schEqF (ιJf.obj x))) ≫
        rA.map (fromSpec.map (eqToHom (uD_obj x).symm)) ≫
        eR.inv.app (uD.obj x)) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison aL uD
      (CategoryTheory.Limits.CategoricalPullback.π₁ fZ aH ⋙ qT) cT αD).IsEquivalence :=
  { faithful := ⟨fun {_ _ _ _} _ => homCJ _ _⟩
    full := atlasZPartHChartJfAbstractFull p g inclW inclV inclT inclZ fZ qT q aH cT rA rJf ιJf
      fib rC topS toSpec fromSpec f φaV aL uD αD sIso hinclZ hinclV.faithful hS_full
      eqCF eqCH homCH eqCSpec homCSpec hιJf_inj schEqF aL_obj_fst aL_obj_snd uD_obj
      eQ eX eT eR eA eF eC eCellJf hCohMaster hIsoW_comp hCommD_comp
    essSurj := atlasZPartHChartJfAbstractEssSurj p g inclW inclV inclT inclZ fZ qT q aH cT rA rJf ιJf
      fib rC topS toSpec fromSpec f φaV aL uD αD sIso compJ hinclW hinclT hinclV hS_essSurj hcompJ
      eqCF homCF eqCH homCH eqCSpec homCSpec schEqF aL_obj_fst aL_obj_snd uD_obj
      compJ_obj_fst compJ_obj_snd
      eQ eX eT eR eA eF eC eCellJf compJ_obj_iso_hom hCohMaster hIsoW_comp hCommD_comp }

/-- Definitional identification between `CategoricalPullback.squareComparison` and
`CatCommSqOver.toFunctorToCategoricalPullback` for plain categories, modulo equality of the
2-cell isomorphism. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfToPullbackIsEquiv
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (a : A ⥤ B) (u : A ⥤ C) (p : B ⥤ D) (b : C ⥤ D) {α₁ α₂ : a ⋙ p ≅ u ⋙ b}
    (hα : α₁ = α₂)
    (h : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p b α₁).IsEquivalence) :
    ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback p b A).obj
      ⟨a, u, α₂⟩).IsEquivalence := by
  subst hα
  exact h

/-- Transport equivalence of a `twoFibreProductLift` fibre functor to the corresponding
`squareComparison` functor. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfLiftToSquareCompEquiv
    {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
    (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g) (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (h : ((twoFibreProductLift.{u, u + 1, u, u + 1} f g A B θ).app t).toFunctor.IsEquivalence) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (A.app t).toFunctor (B.app t).toFunctor (f.app t).toFunctor (g.app t).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ t))).IsEquivalence := by
  rw [← twoFibreProductLift_app_eq_squareComparison θ t]
  exact h

/-- Transport equivalence of a `squareComparison` functor along functor equalities and pointwise
equality of the 2-cell. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfSquareCompEquivOfEq
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {a₁ a₂ : A ⥤ B} {u₁ u₂ : A ⥤ C} {p₁ p₂ : B ⥤ D} {b₁ b₂ : C ⥤ D}
    (ha : a₁ = a₂) (hu : u₁ = u₂) (hp : p₁ = p₂) (hb : b₁ = b₂)
    {α₁ : a₁ ⋙ p₁ ≅ u₁ ⋙ b₁} {α₂ : a₂ ⋙ p₂ ≅ u₂ ⋙ b₂}
    (hα : ∀ x, HEq (α₁.hom.app x) (α₂.hom.app x))
    (h : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a₁ u₁ p₁ b₁ α₁).IsEquivalence) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a₂ u₂ p₂ b₂ α₂).IsEquivalence := by
  subst ha hu hp hb
  have hα' : α₁ = α₂ := Iso.ext (NatTrans.ext (funext fun x => eq_of_heq (hα x)))
  subst hα'
  exact h

/-- Applying two functors to `eqToHom` of a reflexive equality yields the identity morphism.
Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfMap2EqToHomId {C D E : Type*}
    [Category C] [Category D] [Category E] (G : C ⥤ D) (F : D ⥤ E) {X : C} (h : X = X) :
    F.map (G.map (eqToHom h)) = 𝟙 (F.obj (G.obj X)) := by
  rw [eqToHom_refl, G.map_id, F.map_id]

/-- Fibrewise equivalence of the comparison functor for the `H`-chart pullback square at a single
test scheme `b`. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfIsEquivAt {K : Type u}
    [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (A C : Scheme.{u})
    (a : A)
    (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (φ : A ⟶ U_V)
    (ψ : C ⟶ U_W)
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (fZ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (hfZ_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.W.inclusionOver X).left)
      ((Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)))
    (qT : StackOver.Hom (Z.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (A.residueField a))) T.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (A.residueField a))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (Jf : Scheme.{u})
    (ιJf : Jf ⟶ f.fiber a)
    (hjf : AlgebraicGeometry.IsClosedImmersion ιJf)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.W.toStack)
    (hqisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (hρisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hrisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp (aV.vcomp (V.W.inclusionOver Y).left)))
    (sq : TwoCartesianSquareAt (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (cohFst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left)))
    (cohSnd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))
    (hPaste : ∀ (b : Scheme.{u}ᵒᵖ),
      (∀ (v₁ v₂ : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
        (hsch₁ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) =
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁))
        (hsch₂ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) =
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂))
        (fh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁)) ⟶
            ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂)))
        (fs : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁ ⟶
            ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂),
        (q.left.app ⟨b⟩).toFunctor.map ((aH.app ⟨b⟩).toFunctor.map fh) ≫
          (sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₂)) =
        ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₁))) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map fs)) →
        Nonempty (v₁ ⟶ v₂)) ∧
      (∀ (h : (schemeStack H).toSchPseudofunctor.obj ⟨b⟩)
        (s : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj ⟨b⟩)
        (e : (q.left.app ⟨b⟩).toFunctor.obj ((aH.app ⟨b⟩).toFunctor.obj h) ≅
          (aV.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj s))),
        ∃ (v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
          (eh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                  (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v)) ≅ h)
          (es : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v ≅ s),
          ∀ (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) =
              ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v)),
            (q.left.app ⟨b⟩).toFunctor.map ((aH.app ⟨b⟩).toFunctor.map eh.hom) ≫ e.hom =
            ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) ≫
              (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch))) ≫
              (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map es.hom))))
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (hcellJf : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) rJf
        (HodgeAtoms.schemeStackMap ιJf) cellJf).app ⟨b⟩).toFunctor.IsEquivalence)
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (commD_iso : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
          (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left))
        ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).vcomp rT))
    (b : Scheme.{u}ᵒᵖ)
    (hCohMaster_pt : ∀ (c : (schemeStack C).toSchPseudofunctor.obj ⟨b⟩),
      ((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor.map ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app c) =
        (hqisoI.hom.as.app ⟨b⟩).toNatTrans.app
          ((aH.app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj c))) ≫
        (p.left.app ⟨b⟩).toFunctor.map
          (((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
              ((hρisoI.inv.as.app ⟨b⟩).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj c)) ≫
            (cohFst.inv.as.app ⟨b⟩).toNatTrans.app c) ≫
        ((rC.app ⟨b⟩).toFunctor.obj c).iso.hom ≫
        (g.left.app ⟨b⟩).toFunctor.map ((cohSnd.hom.as.app ⟨b⟩).toNatTrans.app c) ≫
        (hrisoI.hom.as.app ⟨b⟩).toNatTrans.app (((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj c))
    (hIsoW_pt : ∀ (x : (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩),
      ((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map ((isoW.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (hfZ_fst.hom.as.app ⟨b⟩).toNatTrans.app ((rJf.app ⟨b⟩).toFunctor.obj x) ≫
          (((cellJf.hom.as.app ⟨b⟩).toNatTrans.app x).fst) ≫
          (cohFst.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) ≫
          ((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
            ((hρisoI.hom.as.app ⟨b⟩).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
                  (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)))))
    (hCommD_pt : ∀ (x : (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩)
      (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) =
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x))),
      ((T.W.inclusionOver Y').left.app ⟨b⟩).toFunctor.map ((commD_iso.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (hqTcomm.some.hom.as.app ⟨b⟩).toNatTrans.app ((rJf.app ⟨b⟩).toFunctor.obj x) ≫
          (((cellJf.hom.as.app ⟨b⟩).toNatTrans.app x).snd) ≫
          (cohSnd.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) ≫
          (rA.app ⟨b⟩).toFunctor.map (eqToHom hsch) ≫
          (hrTiso.some.inv.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x))) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (show (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩ ⥤
          CategoryTheory.Limits.CategoricalPullback (fZ.app ⟨b⟩).toFunctor (aH.app ⟨b⟩).toFunctor from
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
          (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).app ⟨b⟩).toFunctor)
      (show (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩ ⥤
          (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj ⟨b⟩ from
        ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor)
      (CategoryTheory.Limits.CategoricalPullback.π₁ (fZ.app ⟨b⟩).toFunctor (aH.app ⟨b⟩).toFunctor ⋙
        (show Z.W.toStack.toSchPseudofunctor.obj ⟨b⟩ ⥤ T.W.toStack.toSchPseudofunctor.obj ⟨b⟩ from
          (qT.left.app ⟨b⟩).toFunctor))
      (rT.app ⟨b⟩).toFunctor
      (show _ ≅ _ from atlasZPartHChartJfNatIso commD_iso ⟨b⟩)).IsEquivalence := by
  classical
  let t := LocallyDiscrete.mk b
  let CX := X.X.toSchPseudofunctor.obj t
  let CY := Y.X.toSchPseudofunctor.obj t
  let CY' := Y'.X.toSchPseudofunctor.obj t
  let CW := W.W.toStack.toSchPseudofunctor.obj t
  let CV := V.W.toStack.toSchPseudofunctor.obj t
  let CT := T.W.toStack.toSchPseudofunctor.obj t
  let CZ := Z.W.toStack.toSchPseudofunctor.obj t
  let pT : CX ⥤ CY := (p.left.app t).toFunctor
  let gT : CY' ⥤ CY := (g.left.app t).toFunctor
  let inclWT : CW ⥤ CX := ((W.W.inclusionOver X).left.app t).toFunctor
  let inclVT : CV ⥤ CY := ((V.W.inclusionOver Y).left.app t).toFunctor
  let inclTT : CT ⥤ CY' := ((T.W.inclusionOver Y').left.app t).toFunctor
  let inclZT : CZ ⥤ CategoryTheory.Limits.CategoricalPullback pT gT :=
    ((Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.app t).toFunctor
  let fZT : CZ ⥤ CW := (fZ.app t).toFunctor
  let qTmapT : CZ ⥤ CT := (qT.left.app t).toFunctor
  let qtf : CW ⥤ CV := (q.left.app t).toFunctor
  let aHT : (schemeStack H).toSchPseudofunctor.obj t ⥤ CW := (aH.app t).toFunctor
  let cT : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj t ⥤ CT :=
    (rT.app t).toFunctor
  let rAT : (schemeStack A).toSchPseudofunctor.obj t ⥤ CY' := (rA.app t).toFunctor
  let rJfT : (schemeStack Jf).toSchPseudofunctor.obj t ⥤ CZ := (rJf.app t).toFunctor
  let ιJfT : (schemeStack Jf).toSchPseudofunctor.obj t ⥤
      (schemeStack (f.fiber a)).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap ιJf).app t).toFunctor
  let fibT : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t ⥤
      (schemeStack C).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap (f.fiberι a)).app t).toFunctor
  let rCT : (schemeStack C).toSchPseudofunctor.obj t ⥤
      CategoryTheory.Limits.CategoricalPullback pT gT :=
    (rC.app t).toFunctor
  let toSpecT : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t ⥤
      (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app t).toFunctor
  let fromSpecT : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj t ⥤
      (schemeStack A).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app t).toFunctor
  let fT : (schemeStack C).toSchPseudofunctor.obj t ⥤ (schemeStack A).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap f).app t).toFunctor
  let ψT : (schemeStack C).toSchPseudofunctor.obj t ⥤ (schemeStack U_W).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap ψ).app t).toFunctor
  let ρT : (schemeStack U_W).toSchPseudofunctor.obj t ⥤ (schemeStack H).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap ρ).app t).toFunctor
  let φT : (schemeStack A).toSchPseudofunctor.obj t ⥤ (schemeStack U_V).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap φ).app t).toFunctor
  let aVT : (schemeStack U_V).toSchPseudofunctor.obj t ⥤ CV := (aV.app t).toFunctor
  let topST : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t ⥤
      (schemeStack H).toSchPseudofunctor.obj t :=
    fibT ⋙ (ψT ⋙ ρT)
  let φaVT : (schemeStack A).toSchPseudofunctor.obj t ⥤ CV := φT ⋙ aVT
  let aL : (schemeStack Jf).toSchPseudofunctor.obj t ⥤
      CategoryTheory.Limits.CategoricalPullback fZT aHT :=
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
      (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).app t).toFunctor
  let uD : (schemeStack Jf).toSchPseudofunctor.obj t ⥤
      (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj t :=
    ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).app t).toFunctor
  let αD : aL ⋙ (CategoryTheory.Limits.CategoricalPullback.π₁ fZT aHT ⋙ qTmapT) ≅ uD ⋙ cT :=
    atlasZPartHChartJfNatIso commD_iso t
  have objEq : ∀ {S : Scheme.{u}} {x y : (schemeStack S).toSchPseudofunctor.obj t},
      x.down.as = y.down.as → x = y :=
    fun h => ULift.ext (Discrete.ext h)
  have eqOfHom : ∀ {S : Scheme.{u}} {x y : (schemeStack S).toSchPseudofunctor.obj t}
      (f : x ⟶ y), x = y :=
    fun f => ULift.ext (Discrete.ext (Discrete.eq_of_hom f))
  have homSub : ∀ {S : Scheme.{u}} {x y : (schemeStack S).toSchPseudofunctor.obj t}
      (f g : x ⟶ y), f = g :=
    fun {S x y} f g => Subsingleton.elim (α := x.down ⟶ y.down) f g
  have hιJf_inj : ∀ {x y : (schemeStack Jf).toSchPseudofunctor.obj t},
      ιJfT.obj x = ιJfT.obj y → x = y := by
    intro x y hv
    apply objEq
    have : Mono ιJf := (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono ιJf).mp hjf |>.2
    apply (cancel_mono ιJf).mp
    exact congrArg (fun z => z.down.as) hv
  have schEqF : ∀ v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t,
      fT.obj (fibT.obj v) = fromSpecT.obj (toSpecT.obj v) := by
    intro v
    apply objEq
    show (v.down.as ≫ f.fiberι a) ≫ f =
      (v.down.as ≫ f.fiberToSpecResidueField a) ≫ A.fromSpecResidueField a
    rw [Category.assoc, Scheme.Hom.fiber_fac, ← Category.assoc]
  let sIso : ∀ v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t,
      qtf.obj (aHT.obj (topST.obj v)) ⟶ φaVT.obj (fromSpecT.obj (toSpecT.obj v)) := fun v =>
    (sq.comm.hom.as.app t).toNatTrans.app (fibT.obj v) ≫ φaVT.map (eqToHom (schEqF v))
  have hS_full : ∀ (v₁ v₂ : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t)
      (fh : topST.obj v₁ ⟶ topST.obj v₂) (fs : toSpecT.obj v₁ ⟶ toSpecT.obj v₂),
      qtf.map (aHT.map fh) ≫ sIso v₂ = sIso v₁ ≫ φaVT.map (fromSpecT.map fs) →
      Nonempty (v₁ ⟶ v₂) := fun v₁ v₂ fh fs hc =>
    (hPaste b).1 v₁ v₂ (schEqF v₁) (schEqF v₂) fh fs hc
  have hS_essSurj : ∀ (h : (schemeStack H).toSchPseudofunctor.obj t)
      (s : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj t)
      (e : qtf.obj (aHT.obj h) ≅ φaVT.obj (fromSpecT.obj s)),
      ∃ (v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj t)
        (eh : topST.obj v ≅ h) (es : toSpecT.obj v ≅ s),
        qtf.map (aHT.map eh.hom) ≫ e.hom = sIso v ≫ φaVT.map (fromSpecT.map es.hom) := by
    intro h s e
    obtain ⟨v, eh, es, hc⟩ := (hPaste b).2 h s e
    exact ⟨v, eh, es, hc (schEqF v)⟩
  let eCellJf : rJfT ⋙ inclZT ≅ ιJfT ⋙ (fibT ⋙ rCT) := atlasZPartHChartJfNatIso cellJf t
  let compJ : (schemeStack Jf).toSchPseudofunctor.obj t ⥤
      CategoryTheory.Limits.CategoricalPullback inclZT (fibT ⋙ rCT) :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      rJfT ιJfT inclZT (fibT ⋙ rCT) eCellJf
  have hcompJ : compJ.IsEquivalence :=
    atlasZPartHChartJfSquareCompEquivOfEq rfl rfl rfl rfl
      (fun x => heq_of_eq (toNatIso_isoApp_hom_app cellJf t x))
      (atlasZPartHChartJfLiftToSquareCompEquiv _ _ _ _ cellJf t (hcellJf b))
  have aL_obj_fst : ∀ x, (aL.obj x).fst = rJfT.obj x := fun _ => rfl
  have aL_obj_snd : ∀ x, (aL.obj x).snd = topST.obj (ιJfT.obj x) := by
    intro x
    apply objEq
    change x.down.as ≫ (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ) =
      (((x.down.as ≫ ιJf) ≫ f.fiberι a) ≫ ψ) ≫ ρ
    simp only [Category.assoc]
  have uD_obj : ∀ x, uD.obj x = toSpecT.obj (ιJfT.obj x) := by
    intro x
    apply objEq
    change x.down.as ≫ (ιJf ≫ f.fiberToSpecResidueField a) =
      (x.down.as ≫ ιJf) ≫ f.fiberToSpecResidueField a
    simp only [Category.assoc]
  have compJ_obj_fst : ∀ x, (compJ.obj x).fst = rJfT.obj x := fun _ => rfl
  have compJ_obj_snd : ∀ x, (compJ.obj x).snd = ιJfT.obj x := fun _ => rfl
  let eQ : qtf ⋙ inclVT ≅ inclWT ⋙ pT := atlasZPartHChartJfNatIso hqisoI t
  let eX : fZT ⋙ inclWT ≅ inclZT ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ pT gT :=
    atlasZPartHChartJfNatIso hfZ_fst t
  let eT : qTmapT ⋙ inclTT ≅ inclZT ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ pT gT :=
    atlasZPartHChartJfNatIso hqTcomm.some t
  let eR : cT ⋙ inclTT ≅ fromSpecT ⋙ rAT := atlasZPartHChartJfNatIso hrTiso.some t
  let eA : rAT ⋙ gT ≅ φaVT ⋙ inclVT := atlasZPartHChartJfNatIso hrisoI t
  let cohFstNat : rCT ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ pT gT ≅
      ψT ⋙ (aW.app t).toFunctor ⋙ inclWT := atlasZPartHChartJfNatIso cohFst t
  let hρNat : (aW.app t).toFunctor ≅ ρT ⋙ aHT := atlasZPartHChartJfNatIso hρisoI t
  let cohSndNat : rCT ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ pT gT ≅ fT ⋙ rAT :=
    atlasZPartHChartJfNatIso cohSnd t
  let eF : (fibT ⋙ rCT) ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ pT gT ≅
      topST ⋙ aHT ⋙ inclWT :=
    Functor.isoWhiskerLeft fibT cohFstNat ≪≫
    Functor.isoWhiskerLeft (fibT ⋙ ψT) (Functor.isoWhiskerRight hρNat inclWT)
  let eC : (fibT ⋙ rCT) ⋙ CategoryTheory.Limits.CategoricalPullback.π₂ pT gT ≅
      (fibT ⋙ fT) ⋙ rAT :=
    Functor.isoWhiskerLeft fibT cohSndNat
  have wrap_lr1 : ∀ {X Y : CategoryTheory.Limits.CategoricalPullback pT gT}
      {l : X ⟶ X} {r : Y ⟶ Y} (k : X ⟶ Y),
      l = 𝟙 X → r = 𝟙 Y → k = l ≫ k ≫ r := by
    intro _ _ _ _ _ hl hr; rw [hl, hr, Category.id_comp, Category.comp_id]
  have wrap_lr3 : ∀ {X0 X1 X2 X3 : CX} {l : X0 ⟶ X0} {r : X3 ⟶ X3}
      (k1 : X0 ⟶ X1) (k2 : X1 ⟶ X2) (k3 : X2 ⟶ X3),
      l = 𝟙 X0 → r = 𝟙 X3 → k1 ≫ k2 ≫ k3 = l ≫ k1 ≫ k2 ≫ k3 ≫ r := by
    intro _ _ _ _ _ _ _ _ _ hl hr; rw [hl, hr, Category.id_comp, Category.comp_id]
  have wrap_lm5 : ∀ {X0 X1 X2 X3 X4 X5 : CY'} {l : X0 ⟶ X0} {m : X4 ⟶ X4}
      (k1 : X0 ⟶ X1) (k2 : X1 ⟶ X2) (k3 : X2 ⟶ X3) (k4 : X3 ⟶ X4) (k5 : X4 ⟶ X5),
      l = 𝟙 X0 → m = 𝟙 X4 →
      k1 ≫ k2 ≫ k3 ≫ k4 ≫ k5 = l ≫ k1 ≫ k2 ≫ k3 ≫ k4 ≫ m ≫ k5 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl hm; rw [hl, hm, Category.id_comp, Category.id_comp]
  have compJ_obj_iso_hom : ∀ x,
      (compJ.obj x).iso.hom =
        inclZT.map (eqToHom (compJ_obj_fst x)) ≫
        eCellJf.hom.app x ≫
        (fibT ⋙ rCT).map (eqToHom (compJ_obj_snd x).symm) := fun x =>
    wrap_lr1 (eCellJf.hom.app x)
      (by rw [eqToHom_refl, inclZT.map_id]; rfl)
      (by rw [eqToHom_refl, (fibT ⋙ rCT).map_id]; rfl)
  have hCohMaster : ∀ v,
      inclVT.map (sIso v) =
        eQ.hom.app (aHT.obj (topST.obj v)) ≫
        pT.map (eF.inv.app v) ≫
        ((fibT ⋙ rCT).obj v).iso.hom ≫
        gT.map (eC.hom.app v) ≫
        gT.map (rAT.map (eqToHom (schEqF v))) ≫
        eA.hom.app (fromSpecT.obj (toSpecT.obj v)) := by
    intro v
    let s1 : qtf.obj (aHT.obj (topST.obj v)) ⟶ φaVT.obj (fT.obj (fibT.obj v)) :=
      (sq.comm.hom.as.app t).toNatTrans.app (fibT.obj v)
    let s2 : φaVT.obj (fT.obj (fibT.obj v)) ⟶ φaVT.obj (fromSpecT.obj (toSpecT.obj v)) :=
      φaVT.map (eqToHom (schEqF v))
    have hm : inclVT.map (sIso v) = inclVT.map s1 ≫ inclVT.map s2 := inclVT.map_comp s1 s2
    have hAnat : eA.hom.app (fT.obj (fibT.obj v)) ≫ inclVT.map s2 =
        gT.map (rAT.map (eqToHom (schEqF v))) ≫ eA.hom.app (fromSpecT.obj (toSpecT.obj v)) :=
      (eA.hom.naturality (eqToHom (schEqF v))).symm
    have hStep : ∀ {Y0 Y1 Y2 Y3 Y4 Y5 Y6 : CY}
        (k1 : Y0 ⟶ Y1) (k2 : Y1 ⟶ Y2) (k3 : Y2 ⟶ Y3) (k4 : Y3 ⟶ Y4)
        (a : Y4 ⟶ Y5) (b : Y5 ⟶ Y6) (c : Y4 ⟶ Y6),
        a ≫ b = c → (k1 ≫ k2 ≫ k3 ≫ k4 ≫ a) ≫ b = k1 ≫ k2 ≫ k3 ≫ k4 ≫ c := by
      intro _ _ _ _ _ _ _ k1 k2 k3 k4 a b c hab
      simp only [Category.assoc, hab]
    exact hm.trans ((congrArg (· ≫ inclVT.map s2) (hCohMaster_pt (fibT.obj v))).trans
      (hStep _ _ _ _ _ _ _ hAnat))
  have hIsoW_comp : ∀ x,
      inclWT.map (aL.obj x).iso.hom =
        inclWT.map (fZT.map (eqToHom (aL_obj_fst x))) ≫
        eX.hom.app (rJfT.obj x) ≫
        (eCellJf.hom.app x).fst ≫
        eF.hom.app (ιJfT.obj x) ≫
        inclWT.map (aHT.map (eqToHom (aL_obj_snd x).symm)) := by
    intro x
    have h0 : (aL.obj x).iso.hom = (isoW.hom.as.app t).toNatTrans.app x :=
      TauCeti.Stack.twoFiberProduct.liftIso_hom.{u + 1, u, u, u + 1} fZ aH rJf _ isoW t x
    have h1 : inclWT.map (aL.obj x).iso.hom =
        eX.hom.app (rJfT.obj x) ≫ (eCellJf.hom.app x).fst ≫ eF.hom.app (ιJfT.obj x) :=
      (congrArg inclWT.map h0).trans (hIsoW_pt x)
    exact h1.trans (wrap_lr3 _ _ _
      (atlasZPartHChartJfMap2EqToHomId fZT inclWT (aL_obj_fst x))
      (atlasZPartHChartJfMap2EqToHomId aHT inclWT (aL_obj_snd x).symm))
  have hCommD_comp : ∀ x,
      inclTT.map (αD.hom.app x) =
        inclTT.map (qTmapT.map (eqToHom (aL_obj_fst x))) ≫
        eT.hom.app (rJfT.obj x) ≫
        (eCellJf.hom.app x).snd ≫
        eC.hom.app (ιJfT.obj x) ≫
        rAT.map (eqToHom (schEqF (ιJfT.obj x))) ≫
        rAT.map (fromSpecT.map (eqToHom (uD_obj x).symm)) ≫
        eR.inv.app (uD.obj x) := by
    intro x
    have h1 : inclTT.map (αD.hom.app x) =
        eT.hom.app (rJfT.obj x) ≫ (eCellJf.hom.app x).snd ≫ eC.hom.app (ιJfT.obj x) ≫
        rAT.map (eqToHom (schEqF (ιJfT.obj x))) ≫ eR.inv.app (uD.obj x) :=
      hCommD_pt x (schEqF (ιJfT.obj x))
    exact h1.trans (wrap_lm5 _ _ _ _ _
      (atlasZPartHChartJfMap2EqToHomId qTmapT inclTT (aL_obj_fst x))
      (atlasZPartHChartJfMap2EqToHomId fromSpecT rAT (uD_obj x).symm))
  exact atlasZPartHChartJfAbstractEquiv pT gT inclWT inclVT inclTT inclZT fZT qTmapT qtf
    aHT cT rAT rJfT ιJfT fibT rCT topST toSpecT fromSpecT fT φaVT aL uD αD sIso compJ
    (show inclZT.Faithful from (closedSubstack_inclusionOver_fullyFaithful (StackOver.twoFibreProduct p g) Z.W b).faithful)
    (show inclWT.Faithful from (closedSubstack_inclusionOver_fullyFaithful X W.W b).faithful)
    (show inclTT.Faithful from (closedSubstack_inclusionOver_fullyFaithful Y' T.W b).faithful)
    (show inclVT.FullyFaithful from closedSubstack_inclusionOver_fullyFaithful Y V.W b)
    hS_full hS_essSurj hcompJ homSub eqOfHom homSub eqOfHom homSub eqOfHom homSub hιJf_inj schEqF
    aL_obj_fst aL_obj_snd uD_obj compJ_obj_fst compJ_obj_snd
    eQ eX eT eR eA eF eC eCellJf compJ_obj_iso_hom hCohMaster hIsoW_comp hCommD_comp

/-- The comparison for the `H`-chart pullback square of `atlasZPartHChartJfRep` is an
instance-wise equivalence. Step of `atlas_zpart_hchart_jf_rep`. -/
private theorem atlasZPartHChartJfIsEquiv {K : Type u}
    [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (ρ : U_W ⟶ H)
    (A C : Scheme.{u})
    (a : A)
    (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (φ : A ⟶ U_V)
    (ψ : C ⟶ U_W)
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (fZ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (hfZ_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.W.inclusionOver X).left)
      ((Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)))
    (qT : StackOver.Hom (Z.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
              T.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)) ≅
          ((show Z.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (Jf : Scheme.{u})
    (ιJf : Jf ⟶ f.fiber a)
    (hjf : AlgebraicGeometry.IsClosedImmersion ιJf)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.W.toStack)
    (hqisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (hρisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hrisoI : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp (aV.vcomp (V.W.inclusionOver Y).left)))
    (sq : TwoCartesianSquareAt (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f))
    (cohFst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.W.inclusionOver X).left)))
    (cohSnd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA))
    (hPaste : ∀ (b : Scheme.{u}ᵒᵖ),
      (∀ (v₁ v₂ : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
        (hsch₁ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) =
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁))
        (hsch₂ : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) =
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂))
        (fh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁)) ⟶
            ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂)))
        (fs : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₁ ⟶
            ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v₂),
        (q.left.app ⟨b⟩).toFunctor.map ((aH.app ⟨b⟩).toFunctor.map fh) ≫
          (sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₂) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₂)) =
        ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v₁) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch₁))) ≫
          (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map fs)) →
        Nonempty (v₁ ⟶ v₂)) ∧
      (∀ (h : (schemeStack H).toSchPseudofunctor.obj ⟨b⟩)
        (s : (schemeStack (Spec (A.residueField a))).toSchPseudofunctor.obj ⟨b⟩)
        (e : (q.left.app ⟨b⟩).toFunctor.obj ((aH.app ⟨b⟩).toFunctor.obj h) ≅
          (aV.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj s))),
        ∃ (v : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩)
          (eh : ((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                  (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v)) ≅ h)
          (es : ((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v ≅ s),
          ∀ (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) =
              ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj v)),
            (q.left.app ⟨b⟩).toFunctor.map ((aH.app ⟨b⟩).toFunctor.map eh.hom) ≫ e.hom =
            ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj v) ≫
              (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map (eqToHom hsch))) ≫
              (aV.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.map es.hom))))
    (cellJf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      (rJf.vcomp (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap ιJf).vcomp
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)))
    (hcellJf : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) rJf
        (HodgeAtoms.schemeStackMap ιJf) cellJf).app ⟨b⟩).toFunctor.IsEquivalence)
    (isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Jf).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH))
    (commD_iso : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
          (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left))
        ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).vcomp rT))
    (hCohMaster_pt : ∀ (b : Scheme.{u}ᵒᵖ) (c : (schemeStack C).toSchPseudofunctor.obj ⟨b⟩),
      ((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor.map ((sq.comm.hom.as.app ⟨b⟩).toNatTrans.app c) =
        (hqisoI.hom.as.app ⟨b⟩).toNatTrans.app
          ((aH.app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ρ).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj c))) ≫
        (p.left.app ⟨b⟩).toFunctor.map
          (((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
              ((hρisoI.inv.as.app ⟨b⟩).toNatTrans.app (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj c)) ≫
            (cohFst.inv.as.app ⟨b⟩).toNatTrans.app c) ≫
        ((rC.app ⟨b⟩).toFunctor.obj c).iso.hom ≫
        (g.left.app ⟨b⟩).toFunctor.map ((cohSnd.hom.as.app ⟨b⟩).toNatTrans.app c) ≫
        (hrisoI.hom.as.app ⟨b⟩).toNatTrans.app (((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj c))
    (hIsoW_pt : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩),
      ((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map ((isoW.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (hfZ_fst.hom.as.app ⟨b⟩).toNatTrans.app ((rJf.app ⟨b⟩).toFunctor.obj x) ≫
          (((cellJf.hom.as.app ⟨b⟩).toNatTrans.app x).fst) ≫
          (cohFst.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) ≫
          ((W.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
            ((hρisoI.hom.as.app ⟨b⟩).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app ⟨b⟩).toFunctor.obj
                (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
                  (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)))))
    (hCommD_pt : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack Jf).toSchPseudofunctor.obj ⟨b⟩)
      (hsch : ((HodgeAtoms.schemeStackMap f).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) =
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x))),
      ((T.W.inclusionOver Y').left.app ⟨b⟩).toFunctor.map ((commD_iso.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (hqTcomm.some.hom.as.app ⟨b⟩).toNatTrans.app ((rJf.app ⟨b⟩).toFunctor.obj x) ≫
          (((cellJf.hom.as.app ⟨b⟩).toNatTrans.app x).snd) ≫
          (cohSnd.hom.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberι a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x)) ≫
          (rA.app ⟨b⟩).toFunctor.map (eqToHom hsch) ≫
          (hrTiso.some.inv.as.app ⟨b⟩).toNatTrans.app
            (((HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)).app ⟨b⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj x))) :
    IsTwoCartesian
      (show StackInGroupoids.Hom (schemeStack Jf) (twoFibreProductStack fZ aH) from
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
          (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW)
      (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a))
      (show StackInGroupoids.Hom (twoFibreProductStack fZ aH) T.W.toStack from
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left) rT := by
  exact ⟨{
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid
      (twoFibreProductStack fZ aH) T
    isGroupoidValued_target := fun S => StackInGroupoids.isGroupoid T.W.toStack S
    isGroupoidValued_base := fun T => StackInGroupoids.isGroupoid
      (schemeStack (Spec (A.residueField a))) T
    apex := (schemeStack Jf).toSchPseudofunctor
    fst := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fZ aH rJf
      (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW
    snd := HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)
    comm := commD_iso
    isEquivalence := fun b =>
      atlasZPartHChartJfToPullbackIsEquiv _ _ _ _
        (Iso.ext (NatTrans.ext (funext fun x => (toNatIso_isoApp_hom_app commD_iso ⟨b⟩ x).symm)))
        (atlasZPartHChartJfIsEquivAt p g W T V q U_W U_V aW aV H aH ρ A C a f rA rC φ ψ Z fZ
          hfZ_fst qT hqTcomm rT hrTiso Jf ιJf hjf rJf hqisoI hρisoI hrisoI sq cohFst cohSnd
          hPaste cellJf hcellJf isoW commD_iso b
          (hCohMaster_pt b) (hIsoW_pt b) (hCommD_pt b))
    }, rfl, HEq.rfl, HEq.rfl⟩

open Classical in
/-- The scheme-theoretic inverse image `Jf` of the closed substack `Z` in
the scheme fibre `f.fiber a` (from `closedSubstackInverseImageSchemeRep`
along `fiberι ≫ rC`, with its `2`-Cartesian square `hsqJf`) represents the
fibre of the `H`-chart pullback of `qT : Z ⟶ T` (the first projection
`fst_H` of `Z ×_W H` composed with `qT`) at the generic residue-field lift
`rT`, with base map `ιJf ≫ fiberToSpec`. Route: lift `Jf` to the apex
`Z ×_W H` by `(rJf, ιJf ≫ fiberι ≫ ψ ≫ ρ)` (the `W`-isomorphism from
`hrCiso`, `hρ`, `hfZ` through the monomorphism of the closed inclusion of
`W`); at each test scheme the comparison is faithful and full by the
`2`-Cartesian square obtained by pasting `hfullA` with the fibre pullback
square and by `ιJf` a monomorphism, and essentially surjective by that
pasted square's inverse together with the pair description of points of
`X' = X ×_Y Y'` (the `X`-component from `hrCiso` and the apex isomorphism,
the `Y'`-component from `hcomm`, `hrTiso` and the given `T`-isomorphism)
and the square `hsqJf`; naturality is from the lifts. Step of
`stack_flat_proper_atlas_zpart_hchart_rep`. -/
@[blueprint "atlas_zpart_hchart_jf_rep"]
theorem atlasZPartHChartJfRep {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hT : IsInverseImageComponent g V T.1)
    (q : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y))
    (hqfac : Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show W.1.W.toStack.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from
          (W.1.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (hf : IsFinite h) (hfl : Flat h)
    (e : ℕ)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.1.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hred : IsReduced U_W) (hint : IsIntegral U_V)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) η))
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aW t = e)
    (h0e : 0 < e)
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.1.W.toStack)
    (ρ : U_W ⟶ H) (m : ℕ) (hm : 0 < m)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hdegH : ∀ (F' : Type u) [Field F']
      (uH : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme uH (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH uH = m)
    (hρ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U_W).toSchPseudofunctor)
      (G := W.1.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)))
    (hfull : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
      (aH.vcomp q.left) aV)
    (eV : ℕ) (h0eV : 0 < eV) (he : e = m * eV)
    (hdegV : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aV t = eV)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hfA : IsFinite f) (hflA : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (b : U_V) (φ : A ⟶ U_V) (ψ : C ⟶ U_W)
    (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (ht : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrA : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (hrC : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hagen : a ∈ genericPoints A)
    (haonly : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hUgen : b ∈ genericPoints U_V)
    (hφ : Flat φ)
    (hfullA : IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
      (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV))
    (hφa : φ a = b)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (hbgen : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hψgen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψW : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack A).toSchPseudofunctor)
      (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hrCcoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.1.W.toStack.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (q.left.vcomp (V.W.inclusionOver Y).left)
        ((W.1.W.inclusionOver X).left.vcomp p.left))
      (hρiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.1.W.toStack.toSchPseudofunctor))
        aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
      (hriso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left)))
      (sq : TwoCartesianSquareAt (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
          ((HodgeAtoms.schemeStackMap ψ).vcomp
            (aW.vcomp (W.1.W.inclusionOver X).left))
          ((HodgeAtoms.schemeStackMap f).vcomp rA)
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                (W.1.W.inclusionOver X).left).symm p.left) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
              (W.1.W.inclusionOver X).left p.left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqiso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
              (V.W.inclusionOver Y).left).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ) hρiso) q.left) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                      aH q.left)) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
              (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
              (V.W.inclusionOver Y).left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
              ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f)
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                (V.W.inclusionOver Y).left)) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f) hriso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
              g.left).symm))))
    (hdegree : ∀ x : f.fiber a,
      finitePointFiberDegree rC
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) = m * t)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        t)
    [Fintype (f.fiber a)]
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.1.W.toStack)
    (hfZ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.1.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.1.W.inclusionOver X).left)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left)))
    (x0 : f.fiber a) (hx0 : branch x0 = Z)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.1.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
          (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
        Set.univ)
    (RZ : Scheme.{u}) (j : RZ ⟶ f.fiber a)
    (πZ : RZ ⟶ Spec (CommRingCat.of (A.residueField a)))
    (hj : AlgebraicGeometry.IsClosedImmersion j)
    (hπZeq : πZ = j ≫ (f.fiberToSpecResidueField a))
    (hπZfin : IsFinite πZ)
    (hpts : ∀ y : RZ, branch (j.base y) = Z)
    (hsurj : ∀ x : f.fiber a, branch x = Z → ∃ y : RZ, j.base y = x)
    (hresdeg : ∀ y : RZ, πZ.residueDegree y =
      (f.fiberToSpecResidueField a).residueDegree (j.base y))
    (hlen1 : ∀ y : RZ, ((Module.length (RZ.presheaf.stalk y)
          (RZ.presheaf.stalk y)).toNat : ℚ) = 1)
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (hjf : AlgebraicGeometry.IsClosedImmersion ιJf)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (hsqJf : IsTwoCartesian rJf (HodgeAtoms.schemeStackMap ιJf)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)) :
    ∃ (R : SpaceRep
        (show StackInGroupoids.Hom (twoFibreProductStack fZ aH) T.1.W.toStack from
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left) rT)
      (e : yoneda.obj Jf ≅ R.space),
      yoneda.preimage (e.hom ≫ R.toBase) =
        ιJf ≫ (f.fiberToSpecResidueField a) := by
  classical
  obtain ⟨cellJf, hcellJf⟩ := hsqJf.exists_lift_isEquivalence
  have hrCcoh0 := hrCcoh
  obtain ⟨hqisoI, hρisoI, hrisoI, sq, ⟨hcohI⟩⟩ := hrCcoh0
  have hfZ_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.1.W.toStack.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.1.W.inclusionOver X).left)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)) := by
    rw [← hg'proj]
    exact hfZ.some
  let cohFst := atlasZPartHChartJfCohFstIso p g W.1 V q U_W U_V aW aV A C φ f rA rC ψ H aH ρ
    hqisoI hρisoI hrisoI sq hcohI
  let cohSnd := atlasZPartHChartJfCohSndIso p g W.1 V q U_W U_V aW aV A C φ a f rA rC ψ H aH ρ
    hqisoI hρisoI hrisoI sq hcohI
  let isoX : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Jf).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      ((rJf.vcomp fZ).vcomp (W.1.W.inclusionOver X).left)
      (((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH).vcomp
        (W.1.W.inclusionOver X).left) :=
    atlasZPartHChartJfIsoXComposite p g W.1 A C a f rC U_W ψ H aH aW ρ Z.1 fZ Jf ιJf rJf
      cellJf hfZ_fst cohFst hρisoI
  let isoW : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Jf).toSchPseudofunctor) (G := W.1.W.toStack.toSchPseudofunctor))
      (rJf.vcomp fZ)
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)).vcomp aH) :=
    iso_of_vcomp_inclusion_iso W.1.W isoX
  let ℓ : StackInGroupoids.Hom (schemeStack Jf) (twoFibreProductStack fZ aH) :=
    TauCeti.Stack.twoFiberProduct.lift fZ aH rJf
      (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberι a ≫ ψ ≫ ρ)) isoW
  let commD_iso : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (ℓ.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left))
      ((HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a)).vcomp rT) :=
    atlasZPartHChartJfCommDIso p g g' W.1 A C a f rC U_W ψ H aH ρ Z fZ Jf ιJf rJf
      cellJf isoW T.1 qT hqTcomm.some rT rA hrTiso.some cohSnd
  have hD : IsTwoCartesian ℓ
      (HodgeAtoms.schemeStackMap (ιJf ≫ f.fiberToSpecResidueField a))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left) rT :=
    atlasZPartHChartJfIsEquiv p g W.1 T.1 V q U_W U_V aW aV H aH ρ
      A C a f rA rC φ ψ Z.1 fZ hfZ_fst qT hqTcomm rT hrTiso Jf ιJf hjf rJf
      hqisoI hρisoI hrisoI sq cohFst cohSnd
      (fun b => atlasZPartHChartJfSpecialPasteEquiv W.1 V q U_W U_V H A C aH aV ρ ψ φ f a sq b)
      cellJf hcellJf isoW commD_iso
      (fun bs c => atlasZPartHChartJfCohMaster p g W.1 V q U_W U_V aW aV A C φ a f rA rC ψ H aH ρ
        hqisoI hρisoI hrisoI sq hcohI ⟨bs⟩ c)
      (fun bs x => (iso_of_vcomp_inclusion_iso_map_app W.1.W isoX ⟨bs⟩ x).trans
        (atlasZPartHChartJfIsoXComponent p g W.1 A C a f rC U_W ψ H aH aW ρ Z.1 fZ Jf ιJf rJf
          cellJf hfZ_fst cohFst hρisoI ⟨bs⟩ x))
      (fun bs x hsch => atlasZPartHChartJfCommDComponent p g g' W.1 A C a f rC U_W ψ H aH ρ Z fZ Jf
        ιJf rJf cellJf isoW T.1 qT hqTcomm.some rT rA hrTiso.some cohSnd ⟨bs⟩ x hsch)
  obtain ⟨R, e, he⟩ := twoCartesian_schemePullback_rep hD
    (𝟙 (Spec (CommRingCat.of (A.residueField a))))
  have ht1iso : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap (𝟙 (Spec (CommRingCat.of (A.residueField a))))) ≫ rT) rT := by
    have hid : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (HodgeAtoms.schemeStackMap (𝟙 (Spec (CommRingCat.of (A.residueField a)))))
        (𝟙 (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact CategoryTheory.Pseudofunctor.ofPresheafMapId _
    have hw : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((HodgeAtoms.schemeStackMap (𝟙 (Spec (CommRingCat.of (A.residueField a))))) ≫ rT)
        ((𝟙 (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor) ≫ rT) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hid rT
    exact hw ≪≫ Pseudofunctor.StrongTrans.leftUnitor rT
  let isoPB : Limits.pullback (ιJf ≫ f.fiberToSpecResidueField a)
        (𝟙 (Spec (CommRingCat.of (A.residueField a)))) ≅ Jf :=
    asIso (Limits.pullback.fst (ιJf ≫ f.fiberToSpecResidueField a)
      (𝟙 (Spec (CommRingCat.of (A.residueField a)))))
  obtain ⟨R', σ, hσ⟩ := spaceRep_transport_second ht1iso R
  refine ⟨R', yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm, ?_⟩
  have h2 : (yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase =
      yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase := by
    calc (yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase
        = yoneda.map isoPB.inv ≫ e.hom ≫ σ.inv ≫ R'.toBase := by
          rw [Iso.trans_hom, Iso.trans_hom, yoneda.mapIso_hom, Iso.symm_hom isoPB,
            Iso.symm_hom σ]
          simp only [Category.assoc]
      _ = yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase := by
          rw [← hσ]
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rfl
  have hpre : yoneda.preimage (yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase) =
      isoPB.inv ≫ yoneda.preimage (e.hom ≫ R.toBase) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage]
  have h2pb : Limits.pullback.snd (ιJf ≫ f.fiberToSpecResidueField a)
        (𝟙 (Spec (CommRingCat.of (A.residueField a)))) =
      Limits.pullback.fst (ιJf ≫ f.fiberToSpecResidueField a)
        (𝟙 (Spec (CommRingCat.of (A.residueField a)))) ≫
        (ιJf ≫ f.fiberToSpecResidueField a) := by
    rw [← Category.comp_id (Limits.pullback.snd (ιJf ≫ f.fiberToSpecResidueField a)
      (𝟙 (Spec (CommRingCat.of (A.residueField a))))), ← Limits.pullback.condition]
  have h1 : isoPB.inv ≫ Limits.pullback.fst (ιJf ≫ f.fiberToSpecResidueField a)
        (𝟙 (Spec (CommRingCat.of (A.residueField a)))) = 𝟙 _ := by
    have h := isoPB.inv_hom_id
    rwa [asIso_hom] at h
  calc yoneda.preimage ((yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase)
      = yoneda.preimage (yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase) :=
        congrArg yoneda.preimage h2
    _ = isoPB.inv ≫ Limits.pullback.snd (ιJf ≫ f.fiberToSpecResidueField a)
        (𝟙 (Spec (CommRingCat.of (A.residueField a)))) := by
        rw [hpre, he]
    _ = ιJf ≫ f.fiberToSpecResidueField a := by
        rw [h2pb, ← Category.assoc, h1, Category.id_comp]

end HodgeAtoms.Stack

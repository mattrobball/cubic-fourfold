module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.ResidueField
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The scheme point of `schemeStackMap(fromSpec) ≫ (aT ≫ βT)` at the closed
point of Spec κ(fT c) equals `V.pointsMap ηV`. Step of
`cartesian_chart_lift_residue_lift`. -/
@[blueprint "cartesian_chart_lift_residue_lift_point"]
theorem cartesianChartLift_residue_lift_point {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (UW : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (UT : Scheme.{u})
    (aT : StackInGroupoids.Hom (schemeStack UT) T.W.toStack)
    (C : Scheme.{u})
    (fW : C ⟶ UW) (fT : C ⟶ UT)
    (c : C)
    (rWT : StackInGroupoids.Hom (schemeStack C)
      (twoFibreProductStack
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
    (hcompatWTW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fW).vcomp aW)))
    (hcompatWTT : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fT).vcomp aT)))
    (ηW : dmFiniteTypeProperStacks.points W.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
    (eWV : stackPointsMap p.left (W.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap ηV)
    (hwc : StackPoints.ofScheme aW (fW c) = ηW) :
    StackPoints.ofScheme
      ((HodgeAtoms.schemeStackMap (UT.fromSpecResidueField (fT c))).vcomp
        (aT.vcomp ((T.W.inclusionOver Y').left.vcomp g.left)))
      (IsLocalRing.closedPoint _) =
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap ηV := by
  set Vint := Classical.choose (reducedImageFactorization hX hY p hp W) with hVint
  set αW : StackInGroupoids.Hom W.W.toStack Y.X :=
    (W.W.inclusionOver X).left.vcomp p.left with hαW
  set βT : StackInGroupoids.Hom T.W.toStack Y.X :=
    (T.W.inclusionOver Y').left.vcomp g.left with hβT
  have hpeelW : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap fW).vcomp aW) c =
      StackPoints.ofScheme aW (fW c) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact StackPoints.ofScheme_precomp aW fW c
  have hpeelT : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap fT).vcomp aT) c =
      StackPoints.ofScheme aT (fT c) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact StackPoints.ofScheme_precomp aT fT c
  have hpeelGoal : StackPoints.ofScheme
        ((HodgeAtoms.schemeStackMap (UT.fromSpecResidueField (fT c))).vcomp
          (aT.vcomp βT)) (IsLocalRing.closedPoint _) =
      StackPoints.ofScheme (aT.vcomp βT) (fT c) := by
    have h2 : StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap (UT.fromSpecResidueField (fT c))).vcomp
            (aT.vcomp βT)) (IsLocalRing.closedPoint _) =
        StackPoints.ofScheme (aT.vcomp βT)
          (UT.fromSpecResidueField (fT c) (IsLocalRing.closedPoint _)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp (aT.vcomp βT) _ _
    exact h2.trans (congrArg _
      (UT.fromSpecResidueField_apply (fT c) (IsLocalRing.closedPoint _)))
  have hfst : stackPointsMap
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} αW βT)
        (StackPoints.ofScheme rWT c) = ηW := by
    obtain ⟨mW⟩ := hcompatWTW
    refine (stackPointsMap_ofScheme_comp rWT _ c).trans ?_
    refine (StackPoints.ofScheme_eq_of_modification mW c).trans ?_
    exact hpeelW.trans hwc
  have hsnd : stackPointsMap
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} αW βT)
        (StackPoints.ofScheme rWT c) =
      StackPoints.ofScheme aT (fT c) := by
    obtain ⟨mT⟩ := hcompatWTT
    refine (stackPointsMap_ofScheme_comp rWT _ c).trans ?_
    refine (StackPoints.ofScheme_eq_of_modification mT c).trans ?_
    exact hpeelT
  have hα : stackPointsMap αW ηW =
      stackPointsMap p.left (W.W.pointsMap ηW) := by
    have hincl : stackPointsMap (W.W.inclusionOver X).left ηW =
        W.W.pointsMap ηW := by
      rw [← hwc, ClosedSubstack.pointsMap_ofScheme X W.W UW aW (fW c)]
      exact stackPointsMap_ofScheme_comp aW (W.W.inclusionOver X).left (fW c)
    have hcomp : stackPointsMap p.left
          (stackPointsMap (W.W.inclusionOver X).left ηW) =
        stackPointsMap αW ηW :=
      congrFun (stackPointsMap_comp_of_iso (W.W.inclusionOver X).left p.left αW
        (Iso.refl _)) ηW
    rw [← hcomp, hincl]
  have hY : stackPointsMap βT (StackPoints.ofScheme aT (fT c)) =
      stackPointsMap p.left (W.W.pointsMap ηW) := by
    have hcompSnd : stackPointsMap βT (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} αW βT)
          (StackPoints.ofScheme rWT c)) =
        stackPointsMap
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} αW βT).vcomp βT)
          (StackPoints.ofScheme rWT c) :=
      congrFun (stackPointsMap_comp_of_iso _ βT _ (Iso.refl _)) _
    have hcompIso : stackPointsMap αW (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} αW βT)
          (StackPoints.ofScheme rWT c)) =
        stackPointsMap
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} αW βT).vcomp βT)
          (StackPoints.ofScheme rWT c) :=
      congrFun (stackPointsMap_comp_of_iso _
        αW _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} αW βT)) _
    rw [← hsnd, hcompSnd, ← hcompIso, hfst, hα]
  refine hpeelGoal.trans ?_
  refine (stackPointsMap_ofScheme_comp aT βT (fT c)).symm.trans ?_
  exact hY.trans eWV

end HodgeAtoms.Stack

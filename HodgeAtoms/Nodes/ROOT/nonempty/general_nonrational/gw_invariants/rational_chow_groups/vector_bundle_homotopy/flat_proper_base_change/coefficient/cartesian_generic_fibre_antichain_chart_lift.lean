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
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_residue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Compatible étale chart lift for two comparable points of the fibre over
`W` in the Cartesian square `X' = X ×_Y Y'` with the same image in `T` under
the factorisation map induced by the second projection: the points lift to a
scheme `C` with étale charts of `W` and of `T`, a morphism `rC` to `X'`, and a
representably étale morphism to the 2-fibre product stack `W ×_Y T`, their chart
projections to both charts agree, and their residue fields are algebraic
over the residue field of their common projection to the `T` chart. The
dimension of the reduced image of `W` equals the dimension of `W`, as in
`cartesian_generic_fibre_dimension_eq`. Step of
`cartesian_generic_fibre_antichain`. -/
@[blueprint "cartesian_generic_fibre_antichain_chart_lift"]
theorem cartesianGenericFibreAntichain_chartLift {K : Type u} [Field K]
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
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1)
    (ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (ηW : dmFiniteTypeProperStacks.points W.1.W.toStack)
    (ηT : dmFiniteTypeProperStacks.points T.1.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
    (hηZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      ηZ Set.univ)
    (hηW : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
      ηW Set.univ)
    (hηT : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
      ηT Set.univ)
    (hηV : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
      ηV Set.univ)
    (eZW : stackPointsMap g'.left (Z.1.W.pointsMap ηZ) = W.1.W.pointsMap ηW)
    (eZT : stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap ηZ) =
      T.1.W.pointsMap ηT)
    (eWV : stackPointsMap p.left (W.1.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (eTV : stackPointsMap g.left (T.1.W.pointsMap ηT) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (φ : dmFiniteTypeProperStacks.points Z.1.W.toStack →
      dmFiniteTypeProperStacks.points T.1.W.toStack)
    (hφ : ∀ z, T.1.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z))
    (z z' : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (hz : stackPointsMap g'.left (Z.1.W.pointsMap z) = W.1.W.pointsMap ηW)
    (hz' : stackPointsMap g'.left (Z.1.W.pointsMap z') = W.1.W.pointsMap ηW)
    (hgen : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      z' z)
    (hφeq : φ z' = φ z) :
    ∃ (UW UT C : Scheme.{u})
      (aW : StackInGroupoids.Hom (schemeStack UW) W.1.W.toStack)
      (aT : StackInGroupoids.Hom (schemeStack UT) T.1.W.toStack)
      (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
      (rWT : StackInGroupoids.Hom (schemeStack C)
        (twoFibreProductStack
          ((W.1.W.inclusionOver X).left.vcomp p.left)
          ((T.1.W.inclusionOver Y').left.vcomp g.left)))
      (fW : C ⟶ UW) (fT : C ⟶ UT)
      (pT : UT ⟶ Spec (CommRingCat.of K)) (pC : C ⟶ Spec (CommRingCat.of K))
      (c c' : C),
      IsRepresentableWith (HoldsViaSome @Etale) aW ∧
      IsRepresentableWith (HoldsViaSome @Etale) aT ∧
      IsRepresentableWith (HoldsViaSome @Etale) rWT ∧
      c' ⤳ c ∧
      StackPoints.ofScheme rC c = Z.1.W.pointsMap z ∧
      StackPoints.ofScheme rC c' = Z.1.W.pointsMap z' ∧
      StackPoints.ofScheme aW (fW c) = ηW ∧
      StackPoints.ofScheme aW (fW c') = ηW ∧
      StackPoints.ofScheme aT (fT c) = φ z ∧
      StackPoints.ofScheme aT (fT c') = φ z' ∧
      fW c' = fW c ∧
      fT c' = fT c ∧
      pC = fT ≫ pT ∧
      LocallyOfFiniteType pC ∧
      (letI := (fT.residueFieldMap c).hom.toAlgebra
       Algebra.IsAlgebraic (UT.residueField (fT c)) (C.residueField c)) ∧
      (letI := (fT.residueFieldMap c').hom.toAlgebra
       Algebra.IsAlgebraic (UT.residueField (fT c')) (C.residueField c')) := by
  classical
  obtain ⟨UW, aW, _uW, haW, _huW⟩ := cartesianChart_atPoint
    (S := W.1.W.toStackOver X) (closedSubstack_inherits_stack_properties X W.1) ηW
  obtain ⟨UT, aT, _uT, haT, _huT⟩ := cartesianChart_atPoint
    (S := T.1.W.toStackOver Y') (closedSubstack_inherits_stack_properties Y' T.1) (φ z)
  obtain ⟨C, rC, rWT, fW, fT, pT, pC, c, c', hrWT, hspC, hc, hc', hWc, hWc', hTc, hTc',
    hcompatW, hcompatT, hcompatWTW, hcompatWTT, hpC, hfin⟩ :=
    cartesianChartLift_package hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      W.1 T.1 Z ηW φ hφ z z' hz hz' hgen hφeq UW aW haW UT aT haT
      ⟨_uW, _huW⟩ ⟨_uT, _huT⟩
  have hfW : fW c' = fW c :=
    etaleChart_eq_of_specializes_of_map_eq (W.1.W.toStackOver X)
      (closedSubstack_inherits_stack_properties X W.1) aW haW (fW c') (fW c)
      (hspC.map fW.continuous) (hWc'.trans hWc.symm)
  have hφeq' : (φ z' : StackPoints T.1.W.toStack)
      = (φ z : StackPoints T.1.W.toStack) := hφeq
  have hfT : fT c' = fT c :=
    etaleChart_eq_of_specializes_of_map_eq (T.1.W.toStackOver Y')
      (closedSubstack_inherits_stack_properties Y' T.1) aT haT (fT c') (fT c)
      (hspC.map fT.continuous) (hTc'.trans (hφeq'.trans hTc.symm))
  obtain ⟨halg, halg'⟩ := cartesianChartLift_residue hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k W.1 hV (W.2.1.trans hV.symm) T.1 Z UW aW haW UT aT haT C rC fW fT pT pC
    c c' hcompatW hcompatT rWT hrWT hcompatWTW hcompatWTT hpC hfin ηW hηW ηV hηV eWV hWc hWc'
  exact ⟨UW, UT, C, aW, aT, rC, rWT, fW, fT, pT, pC, c, c', haW, haT, hrWT, hspC, hc, hc',
    hWc, hWc', hTc, hTc', hfW, hfT, hpC, hfin, halg, halg'⟩

end HodgeAtoms.Stack

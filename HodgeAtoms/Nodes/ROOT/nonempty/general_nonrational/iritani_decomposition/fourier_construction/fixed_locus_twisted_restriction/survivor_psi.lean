module
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi_relative2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor (CoGrothendieck)
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "cm(" x ")" => CoGrothendieck.map x

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local irreducible] markedMapPull markedMapPullComp
attribute [local instance_reducible] StackOver.toOver StackOver.ofSlice stableMapDMRealization
/-- The forgetful classifier agrees with the actual marked domains on every arrow. -/
theorem bigJFixed_survivor_tau {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (g : sliceExtension P.fullsubcategory ⟶ markedCurveStack n)
    (j : P.fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
    (hj : IsSliceInclusion.{1,0,0,1} P.fullsubcategory j)
    (hg : liftStrongTrans.{1} (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
      markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P) :
    let J := sliceExtensionTotalComparison P.fullsubcategory ⋙ cm(P.ι)
    let A := fun z => (J.obj z).fiber.of.obj.curve
    ∃ t : ∀ z : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (familyOf (cm(g).obj z).fiber).space.left.obj ≅ yoneda.obj (A z).total,
      (∀ z, (t z).hom ≫ yoneda.map ((A z).toBase ≫ eqToHom z.fiber.2) =
        (familyOf (cm(g).obj z).fiber).space.hom.hom) ∧
      (∀ z j, ((familyOf (cm(g).obj z).fiber).marking j).hom ≫ (t z).hom =
        yoneda.map (eqToHom z.fiber.2.symm ≫ (A z).marking j)) ∧
      ∀ {z w} (u : z ⟶ w), HodgeAtoms.Stack.markedCurveTotalMap (cm(g).map u) ≫ (t w).hom =
        (t z).hom ≫ yoneda.map (markedMapCurveMap (J.map u)) := by
  intro J A
  refine (verticalRelativeClassifierTau P (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g)
    hg hj (b' := g) ⟨Iso.refl _⟩).elim fun t ht => ?_
  refine ⟨t,ht.2.1,?_,fun {z w} u => ?_⟩
  · intro z l
    have aux {X X' Z : Scheme.{0}} (e : X = X') (u : yoneda.obj X' ⟶ yoneda.obj Z)
        (f : X ⟶ Z) (h : yoneda.map (eqToHom e) ≫ u = yoneda.map f) :
        u = yoneda.map (eqToHom e.symm ≫ f) := by
      subst e
      simpa using h
    exact aux z.fiber.2 _ _ (ht.2.2 z l)
  · have hmap := bigJFixed_loop_inclusion P ((sliceExtensionTotalComparison P.fullsubcategory).map u)
    exact (ht.1 z w u).trans (congrArg (fun k => (t z).hom ≫ yoneda.map k) hmap.symm)

/-- The ordinary psi line is represented on the actual functor of stable domains. -/
theorem bigJFixed_survivor_psi (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β)) (i : Fin n)
    (B : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X)
    (hB : stackFiniteLocallyFree_toEtale B ≅ stableMapPsiPowerCotangentModule Y n β hM.1
      (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i)
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    let M := stableMapDMRealization Y n β
    ∃ g : M.X.toSchPseudofunctor ⟶ markedCurveStack n,
      Nonempty (B.carrier ≅ (stackFiniteLocallyFree_pullback (Z := M.X) g L).carrier) ∧
      ∃ t : ∀ z : M.X.toSchPseudofunctor.CoGrothendieck,
        (familyOf (cm(g).obj z).fiber).space.left.obj ≅ yoneda.obj ((stableMapCurve Y n β).obj z),
      (∀ z, (t z).hom ≫ yoneda.map (stableMapCurveBase z) =
        (familyOf (cm(g).obj z).fiber).space.hom.hom) ∧
      (∀ z j, ((familyOf (cm(g).obj z).fiber).marking j).hom ≫ (t z).hom =
        yoneda.map (stableMapCurveMark j z).1) ∧
      ∀ {z w} (u : z ⟶ w), HodgeAtoms.Stack.markedCurveTotalMap (cm(g).map u) ≫ (t w).hom =
        (t z).hom ≫ yoneda.map ((stableMapCurve Y n β).map u) := by
  intro M
  let := degreeStableMapProperty_isClosed Y n β
  refine (verticalOrdinaryClassifier Y n β hG).elim fun g h => h.elim fun j hj₀ => ?_
  have hj := hj₀.1
  let hg := hj₀.2.some
  have h := verticalCotangentTests Y n β hM i g j hj ⟨hg⟩ B hB
  have e := isMarkedCotangentRepresentationAlong_unique i (X := M.X) g h
    (isMarkedCotangentRepresentationAlong_pullback i hG hS (X := M.X) g hL)
  refine ⟨g,e,?_⟩
  let D := degreeStableMapProperty Y n β
  let d : sliceExtension D.fullsubcategory ⟶ markedCurveStack n := g
  let l : D.fullsubcategory ⟶ (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp (sliceExtension D.fullsubcategory) := j
  have H := @bigJFixed_survivor_tau _ _ Y.structureMap n D (degreeStableMapProperty_isClosed Y n β) d l hj hg
  exact H

end HodgeAtoms.Stack

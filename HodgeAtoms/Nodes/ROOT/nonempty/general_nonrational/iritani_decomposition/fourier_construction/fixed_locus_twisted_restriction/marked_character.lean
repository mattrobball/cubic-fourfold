module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_trivial

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- For a fixed stable map, retain the represented marked line and
the label comparison of its classifying map. -/
theorem bigJFixed_marked_character (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let V := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (r : A.action ⟶ π.comp V.1)
      (_hr : IsTorsorQuotientCoconeEvaluationId T F
        ⟨V.1,stackActionQuotient_isStack T F A _ _ V.2.property⟩ A r (𝟙 _))
      {j : V.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension V.1)}
      (_hj : IsSliceInclusion.{1,0,0,1} V.1 j)
      (K : StackFiniteLocallyFreeModule P.X)
      (_eK : (stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L).carrier ≅ K.carrier),
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
      ∃ u : P.X.toSchPseudofunctor ⟶ markedCurveStack n,
        Nonempty (K.carrier ≅ (stackFiniteLocallyFree_pullback (Z := P.X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) u N).carrier) ∧
        Nonempty ((r ≫ π.whiskerLeft j) ≫ π.whiskerLeft
          ((Over.forget S).op.toPseudofunctor.whiskerLeft u) ≅ a ≫ c) := by
  intro X F A α P Q q L hL
  let := degreeStableMapProperty_isClosed Y n β
  exact bigJFixed_marked_weight T X.stack (degreeStableMapCoherentAction Y T hT n β)
    n i (stableMapLabelledCurveForgetting Y T hT n β).choose F α L
      ((isStableMapQuotientMarkedLine_iff Y T hT n β (𝟙 T) i L).mp hL)
end HodgeAtoms

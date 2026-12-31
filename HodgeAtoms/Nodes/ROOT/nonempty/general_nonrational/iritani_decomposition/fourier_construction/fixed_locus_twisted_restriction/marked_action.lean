module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_trivial

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- The zero character test on the quotient marked line implies trivial
action of all labels on the represented cotangent line of the fixed family. -/
theorem bigJFixed_marked_action (Y : SmoothProjectiveComplexVariety)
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
    ∀ {desc : _} (hp : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F A (𝟙 _) desc)
      (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
      ∀ (E : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X),
      ((stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L).carrier ≅
        (stackFiniteLocallyFree_pullback (Z := P.X) (Y := (StackOver.ofSlice F.val F.property.1 F.property.2).X) (trivialActionQuotientProjection T F desc hp).left E).carrier) →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        ∀ (U : Over S) (x : F.val.obj ⟨op U⟩) (g : U ⟶ (T).X) (s : _),
          N.carrier.val.map (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op s = s := by
  refine fun F α {desc} hp L hL E h => ?_
  exact bigJFixed_marked_presentation T (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack
    (degreeStableMapCoherentAction Y T hT n β) n i (stableMapLabelledCurveForgetting Y T hT n β).choose
    F α hp L (bigJFixed_marked_trivial Y T hT n β (𝟙 T) i L hL) E h
end HodgeAtoms

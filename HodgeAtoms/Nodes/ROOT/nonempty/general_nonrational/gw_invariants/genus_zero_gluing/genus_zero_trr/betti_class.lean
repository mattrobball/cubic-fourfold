module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_cycle
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationBlockAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BettiWeil Chow.StacksHomotopyBridge

set_option backward.isDefEq.respectTransparency false

/-- The Betti cycle class in the cohomology ring, normalized using the project
Tate coordinate for rational fundamental classes. -/
@[blueprint "HodgeAtoms.trrBetti_class"]
def trrBetti_class (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (i : ℤ) :
    Stacks.Chow.codimensionChowGroup ℂ X.obj.hom i →+ bettiWeil.toWeilData.H X :=
  (bettiGrade X (2 * i)).subtype.toAddMonoidHom.comp
    ((tateTwistCoordinates (V := bettiGrade X (2 * i)) bettiCoord i).toLinearMap.toAddMonoidHom.comp
      (bettiWeil.toWeilData.cycleClass X i))

/-- Normalized classes commute with every total class. -/
@[blueprint "HodgeAtoms.trrBetti_class_comm"]
theorem trrBetti_class_comm (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (i : ℤ)
    (x : Stacks.Chow.codimensionChowGroup ℂ X.obj.hom i) (z : bettiWeil.toWeilData.H X) :
    trrBetti_class X i x * z = z * trrBetti_class X i x := by
  exact WeilData.mul_comm_of_mem_grade_two_mul (W := bettiWeil.toWeilData) (X := X) (n := i)
    (x := trrBetti_class X i x)
    (tateTwistCoordinates (V := bettiGrade X (2 * i)) bettiCoord i
      (bettiWeil.toWeilData.cycleClass X i x)).property z

/-- Gysin pullback of Chow classes becomes cohomology pullback. -/
@[blueprint "HodgeAtoms.trrBetti_class_pull"]
theorem trrBetti_class_pull {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory}
    (f : X ⟶ Y) (i : ℤ) (y : Stacks.Chow.codimensionChowGroup ℂ Y.obj.hom i) :
    trrBetti_class X i (Stacks.Chow.codimensionGysin X.obj.hom Y.obj.hom (Over.w f.hom) i y) =
      bettiWeil.toWeilData.pull f (trrBetti_class Y i y) := by
  let W := bettiWeil.toWeilData
  change (tateTwistCoordinates (V := bettiGrade X (2 * i)) bettiCoord i
    (W.cycleClass X i _)).val = _
  rw [show W.cycleClass X i (Stacks.Chow.codimensionGysin X.obj.hom Y.obj.hom (Over.w f.hom) i y) =
    W.pullTw f _ _ (W.cycleClass Y i y) from bettiWeil.cycleClassPullback f i y]
  exact congrArg Subtype.val (tateTwistCoordinates_map bettiCoord i
    (W.pullDeg f (2 * i)) (W.cycleClass Y i y))

/-- Multiplicativity in the same normalization, in all integer codimensions. -/
@[blueprint "HodgeAtoms.trrBetti_class_mul"]
theorem trrBetti_class_mul (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (i j : ℤ)
    (x : Stacks.Chow.codimensionChowGroup ℂ X.obj.hom i)
    (y : Stacks.Chow.codimensionChowGroup ℂ X.obj.hom j) :
    trrBetti_class X (i + j) (Stacks.Chow.codimensionIntersectionProduct ℂ X.obj.hom i j x y) =
      trrBetti_class X i x * trrBetti_class X j y := by
  let W := bettiWeil.toWeilData
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  change (tateTwistCoordinates (V := bettiGrade X (2 * (i + j))) bettiCoord (i + j)
    (W.cycleClass X (i + j) _)).val = _
  have hm : W.CycleClassMul := T.cycleClassAxiom.mul
  rw [hm X i j x y]
  exact congrArg Subtype.val (bettiUntwist_tateCup
    (W.cup X (2 * i) (2 * j) (2 * (i + j)) (by ring)) i j (i + j) rfl
    (W.cycleClass X i x) (W.cycleClass X j y))

/-- The normalized class realizes the total cycle pairing. -/
@[blueprint "HodgeAtoms.trrBetti_class_apply"]
theorem trrBetti_class_apply (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsLocallyNoetherian X.obj.left]
    [IsProjective X.obj.hom] [LocallyOfFiniteType (X.obj.left ↘ Spec (.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.obj.hom] [Smooth X.obj.hom] (c k : ℕ)
    (h : 2 * c + 2 * k = 2 * m)
    (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ))
    (A : bettiWeil.toWeilData.H X) :
    let ξ := trrBetti_class X c
      (chowGroupToCodimension X.obj.hom k c (tauCeti_chowEquiv X.obj.hom k x))
    totalMixedKroneckerPairing ℚ (bettiSpace X) A
        (projectiveCycleClassTotal X.obj (Int.ofNat k) (1 ⊗ₜ[ℤ] x)) =
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
        ((show ⨁ i, bettiNatPiece X i from ξ * A) (2 * m))).hom (rationalFundamentalClass m X.obj) := by
  intro ξ
  obtain ⟨u, hu, he⟩ := trrBetti_cycle X m c k h x
  have hξ : ξ = DirectSum.of (bettiNatPiece X) (2 * c) u := by
    change (tateTwistCoordinates (V := bettiGrade X (2 * c)) bettiCoord c
      (bettiWeil.toWeilData.cycleClass X c _)).val = _
    rw [hu]
    exact tateTwistCoordinates_bettiToTw _ _ _ _ _ _
  rw [hξ]
  exact he A

end HodgeAtoms

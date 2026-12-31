module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.seidel_end_borel_coefficient
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.change.fixed_component_borel_chern_compatibility
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace (Space(V))
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

/-- Check the evaluations, equivariant obstruction theories and Borel cotangent
classes against their actual geometric definitions in a single homological
degree of the fixed stable end. -/
@[blueprint "is_geometric_stable_map_fixed_end_data"]
def IsGeometricStableMapFixedEndData
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (m : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : GTor(r) ⟶ T)
    (F : Over S) (i : StackOver.Hom (Rep(F)) (Rep(Y.over)))
    [MulAction ℂˣ (An(Y.over))] [ContinuousSMul ℂˣ (An(Y.over))]
    (b : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
    (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
    (atInfinity : Bool) (R : StableMapFixedPresentation Y T hT (m + 2) β ρ) :
    let attaching := if atInfinity then (Fin.last m).castSucc else Fin.last (m + 1)
    let P := stableMapFixedEvaluationPreimage Y T hT (m + 2) β ρ attaching F i R
    SeidelStableEndBorelData (forget := P.2.1) (attaching := P.2.2) (W := Space(Y.over))
      m atInfinity → Prop := by
  intro attaching P D
  exact
    (∀ j : Fin (m + 1), D.marked j =
      @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ P.2.1
        (stableMapMarkedEvaluationOver Y T hT (m + 2) β ρ (attaching.succAbove j))) ∧
    ∀ c,
      let G := D.components c
      let X := stableMapEquivariantChowStack Y T hT (m + 2) β ρ
      IsNaturalStableMapObstructionTheory Y T hT ρ (m + 2) β G.obstruction ∧
      ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient (GTor(r)) X.stack X.action).X),
        IsStableMapQuotientMarkedLine Y T hT (m + 2) β ρ attaching L →
          FixedComponentBorelChernCompatibility G b o L (D.cotangent c)

end HodgeAtoms

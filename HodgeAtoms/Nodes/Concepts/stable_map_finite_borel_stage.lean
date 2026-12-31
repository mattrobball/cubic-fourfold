module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import TauCeti.AlgebraicGeometry.Curves.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The finite Borel descendant stage for one homological degree, built from the
mixed virtual cycle, marked lines and proper evaluation.

This is over `ℂ` throughout: complex points, the `ℂˣ` Borel approximation, and
the stable-map and Edidin–Graham libraries at `K := ℂ`. The inputs are explicit
hypotheses, not consequences of a bare obstruction theory: the target product
`P` integral, locally Noetherian, projective and of finite type over `S`; a
smooth base of dimension `s`; a full `BehrendFantechiConeWitness` (global
presentation, presenting bundle, homotopy isomorphism, inverse-image cone);
the represented base and target identified with the Borel stages by
homeomorphisms; a mixed evaluation product, which includes properness of
`ev`; and invertible pullbacks of the quotient marked lines. See the node
file for the full statement. -/
@[blueprint "stable_map_finite_borel_stage"]
def stableMapFiniteBorelStage {C : Type*}
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G ⟶ T) (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (orientation : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s))
    (B : Over S) (Y : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation Z s) :=
  let X₀ := stableMapEquivariantChowStack X T hT n β ρ
  let q := stackActionQuotientForget G X₀.stack X₀.action
  let M := a.mixed q
  let target := schemeActionEquivariantChowStack T X.over ρ
  let z := stackActionQuotientForget G target.stack target.action
  let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
  fun [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hM : IsSeparatedDMFiniteType M)
    (base : StackOver S) (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)) (f : StackOver.Hom M base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
    (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀)
    (br : StackOver.Hom _ (schemeOverStack B)) (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y)))
    (ev : StackOver.Hom M (schemeOverStack P))
    (evaluation : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
    (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient G X₀.stack X₀.action).X //
      IsStableMapQuotientMarkedLine X T hT n β ρ i L}) =>
    let line (i : Fin n) := stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines i).val)
    fun (invertible : ∀ i, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) (line i)) =>
    let m := (r₀ : ℤ) - r₁
    let cone := H.presentation
    let analytic := geometricBorelEvaluationProjections s n B Y eB eY
    let result : FiniteBorelDescendantStage C n s (2 * s) (borelApproximation Z s) (borelApproximation PUnit s) :=
      { orientation := orientation, P := P, p := analytic.1, pr := analytic.2
        M := fun _ => M, hM := fun _ => hM
        E := fun _ => cone.bundle, hE := fun _ => cone.bundleDM
        bundle := fun _ => cone.projection, flat := fun _ => cone.projectionFlat
        rank := fun _ => r₁, pureDim := fun _ => cone.projectionDim
        v := fun _ => m
        homotopy := fun _ => by
          rw [show m + (s : ℤ) = (s : ℤ) + r₀ - r₁ by dsimp [m]; omega]
          exact cone.homotopy
        cone := fun _ => closedSubstackFundamentalChowClass cone.bundle cone.bundleDM
          (cone.cone.subcone.inverseImage cone.quotient.left) (m + s + r₁)
        psi := fun _ i => by
          letI := invertible i
          exact firstChernChowOperation M hM (line i)
        hP := hP, ev := fun _ => ev, proper := fun _ => evaluation.2.2.2.1 }
    result

end HodgeAtoms

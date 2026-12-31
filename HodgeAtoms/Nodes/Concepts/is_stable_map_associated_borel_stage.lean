module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Match a stage on a single curve class with the actual good-pair diagram,
the descended cone and the oriented analytic models with their orbit markings. -/
@[blueprint "is_stable_map_associated_borel_stage"]
def IsStableMapAssociatedBorelStage
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)] (ρ : G ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s)) :=
  let M := stableMapEquivariantChowStack X T hT n β ρ
  let q := stackActionQuotientForget G M.stack M.action
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let z := stackActionQuotientForget G Z.stack Z.action
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  letI := a.pair.action
  letI := stage.hausdorff
  letI := stage.compact
  letI := stage.charts
  fun (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S)
    (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)) (f : StackOver.Hom (a.mixed q) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
    (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀) =>
    BorelStageComplexOrientation s stage.orientation ∧
    ∃ (Y : Over B.left)
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
      (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s)
      (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (Rep ((Over.map B.hom).obj Y))),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
      BorelAssociatedBundleChart s U X.over B Y a.pair.torsorObject.π cover coordinates eB eY ∧
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G).X) (X := U))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover ∧
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over _ rep cover yr ∧
      let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
      ∃ (hInt : AlgebraicGeometry.IsIntegral P.left) (hNoeth : IsLocallyNoetherian P.left)
        (hProj : IsProjective P.hom) (hFT : LocallyOfFiniteType (P.left ↘ S))
        (hP : IsSeparatedDMFiniteType (Rep P)) (br : StackOver.Hom _ (Rep B))
        (ev : StackOver.Hom (a.mixed q) (Rep P))
        (marks : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
        (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient G M.stack M.action).X //
          IsStableMapQuotientMarkedLine X T hT n β ρ i L}),
        letI := hInt
        letI := hNoeth
        letI := hProj
        letI := hFT
        let build := stableMapFiniteBorelStage (C := PUnit) X T hT ρ n β a s stage.orientation
          B Y eB eY hP hM base smooth f E r₁ r₀ H br yr ev marks lines
        ∃ inv, stage = build inv

end HodgeAtoms

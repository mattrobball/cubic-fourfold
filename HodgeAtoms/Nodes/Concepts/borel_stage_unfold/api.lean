module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage

/-! # Elimination lemmas for the two sealed stage definitions

The stage definitions `IsGeometricStableMapBorelStage` and
`IsStableMapAssociatedBorelStage` are sealed, so files that do not own their
bodies cannot destructure a hypothesis of that type. These lemmas state the
defining bodies as their conclusions; they are proved by `exact` against the
definition in this file, which sees the sealed bodies.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)

section GeometricUnfold

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Eliminate a geometric Borel stage into its defining components. -/
theorem IsGeometricStableMapBorelStage.unfold
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s))
    (h : IsGeometricStableMapBorelStage Y n β s stage) :
    let hT : IsSplitTorusOver T1 := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T1 hT n β).descendedAction
    let base : StackOver S0 := ⟨schemeStack S0, 𝟙 (schemeStack S0).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S0).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T1 M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T1 base (schemeStack_isDeligneMumford S0)).isAlgebraicStack
    let q := stackActionQuotientForget T1 X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
    ∃ (actS : DmStackGroupAction (G := (T1).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T1).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat (T1).X.hom))
      (r₁ r₀ : ℕ) (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A),
      IsNaturalStableMapObstructionTheory Y T1 hT (𝟙 T1) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      IsAbsoluteMixedObstructionDescent X E A ∧ a.pair.dimension = s + 1 ∧
      ∃ (hB : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
        (H' : BehrendFantechiConeWitness ((X.comparisons j).mixedDM a) hB (A.diagram.stage a)
          (A.stage a) r₁ r₀),
        HEq H' (H.stage a) ∧
        IsStableMapAssociatedBorelStage Y T1 hT (𝟙 T1) n β a s stage ((X.comparisons j).mixedDM a)
          (a.mixed D.baseAction) hB (A.diagram.stage a) (A.stage a) r₁ r₀ H' := by
  exact h

end GeometricUnfold

section AssociatedUnfold

local notation "G1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S0)

/-- Eliminate an associated Borel stage into its defining components. -/
theorem IsStableMapAssociatedBorelStage.unfold
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S0)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)] (ρ : G1 ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s)) :
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget G1 M.stack M.action
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let z := stackActionQuotientForget G1 Z.stack Z.action
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    letI := stage.hausdorff
    letI := stage.compact
    letI := stage.charts
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S0)
      (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)) (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀),
      IsStableMapAssociatedBorelStage X T hT ρ n β a s stage hM base smooth f E r₁ r₀ H →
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
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S0 (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
      BorelAssociatedBundleChart s U X.over B Y a.pair.torsorObject.π cover coordinates eB eY ∧
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G1).X) (X := U))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover ∧
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over _ rep cover yr ∧
      let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
      ∃ (hInt : AlgebraicGeometry.IsIntegral P.left) (hNoeth : IsLocallyNoetherian P.left)
        (hProj : IsProjective P.hom) (hFT : LocallyOfFiniteType (P.left ↘ S0))
        (hP : IsSeparatedDMFiniteType (Rep P)) (br : StackOver.Hom _ (Rep B))
        (ev : StackOver.Hom (a.mixed q) (Rep P))
        (marks : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
        (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient G1 M.stack M.action).X //
          IsStableMapQuotientMarkedLine X T hT n β ρ i L}),
        letI := hInt
        letI := hNoeth
        letI := hProj
        letI := hFT
        let build := stableMapFiniteBorelStage (C := PUnit) X T hT ρ n β a s stage.orientation
          B Y eB eY hP hM base smooth f E r₁ r₀ H br yr ev marks lines
        ∃ inv, stage = build inv := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact h

end AssociatedUnfold

end HodgeAtoms

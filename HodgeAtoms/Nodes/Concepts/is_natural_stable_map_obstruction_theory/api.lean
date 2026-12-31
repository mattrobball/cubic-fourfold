module

public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Clause 3a of `IsNaturalStableMapObstructionTheory`: for any compatible descended family `A`
and stable good pair `a`, there exists an algebraic associated bundle `(Z, cover)` over the
good-pair quotient. -/
theorem IsNaturalStableMapObstructionTheory.exists_associated_bundle
    {Y : SmoothProjectiveComplexVariety}
    {T : Grp (Over S)} {hT : IsSplitTorusOver T} [ModObj T.X Y.over]
    {r : ℕ} {ρ : GTor(r) ⟶ T} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {act : DmStackGroupAction (G := (GTor(r)).X)
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase}
    {actS : DmStackGroupAction (G := (GTor(r)).X)
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).X
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).toBase}
    {m : EquivariantDmStackMorphism
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).X
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).toBase
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase act actS}
    {E : EquivariantPerfectObstructionTheory
      (X := (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver)
      (Y := StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor))
      m (stableMapEquivariantChowStack Y T hT n β ρ).isDM.1
      (schemeStack_isDeligneMumford S).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford (GTor(r))
        (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver
        (stableMapEquivariantChowStack Y T hT n β ρ).isDM.1)
      (groupSchemeActionProduct_isDeligneMumford (GTor(r))
        (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor))
        (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (GTor(r)).X.hom)}
    (hNat : IsNaturalStableMapObstructionTheory Y T hT ρ n β E)
    {j : ℤ} {r₁ r₀ : ℕ} (hRanks : E.underlying.HasRanks r₁ r₀)
    {A : EdidinGrahamCompatibleObstructionTheories
      (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget (GTor(r))
        (stableMapEquivariantChowStack Y T hT n β ρ).stack
        (stableMapEquivariantChowStack Y T hT n β ρ).action))
      ((stableMapEquivariantChowStack Y T hT n β ρ).comparisons j) 0 r₁ r₀}
    (hDesc : IsAbsoluteMixedObstructionDescent (stableMapEquivariantChowStack Y T hT n β ρ) E A)
    (a : EdidinGrahamStablePair (K := ℂ) r j
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.chowDimension) :
    letI := a.pair.torsorObject.act
    let actU := ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E)
    let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
    ∃ (Z : Over a.pair.quotient.left)
      (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
      IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover := by
  exact ((hNat.2.2 j r₁ r₀ hRanks).2 A hDesc a).1

/-- Clause 3b of `IsNaturalStableMapObstructionTheory`: for any compatible descended family `A`,
stable good pair `a`, and algebraic associated bundle `(Z, cover)`, the stage obstruction theory
`A.stage a` satisfies `IsMixedStableMapObstructionArrow`. -/
theorem IsNaturalStableMapObstructionTheory.mixed_arrow
    {Y : SmoothProjectiveComplexVariety}
    {T : Grp (Over S)} {hT : IsSplitTorusOver T} [ModObj T.X Y.over]
    {r : ℕ} {ρ : GTor(r) ⟶ T} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {act : DmStackGroupAction (G := (GTor(r)).X)
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase}
    {actS : DmStackGroupAction (G := (GTor(r)).X)
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).X
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).toBase}
    {m : EquivariantDmStackMorphism
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).X
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase
      (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)).toBase
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.toBase act actS}
    {E : EquivariantPerfectObstructionTheory
      (X := (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver)
      (Y := StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor))
      m (stableMapEquivariantChowStack Y T hT n β ρ).isDM.1
      (schemeStack_isDeligneMumford S).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford (GTor(r))
        (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver
        (stableMapEquivariantChowStack Y T hT n β ρ).isDM.1)
      (groupSchemeActionProduct_isDeligneMumford (GTor(r))
        (StackOver.mk (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor))
        (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (GTor(r)).X.hom)}
    (hNat : IsNaturalStableMapObstructionTheory Y T hT ρ n β E)
    {j : ℤ} {r₁ r₀ : ℕ} (hRanks : E.underlying.HasRanks r₁ r₀)
    {A : EdidinGrahamCompatibleObstructionTheories
      (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget (GTor(r))
        (stableMapEquivariantChowStack Y T hT n β ρ).stack
        (stableMapEquivariantChowStack Y T hT n β ρ).action))
      ((stableMapEquivariantChowStack Y T hT n β ρ).comparisons j) 0 r₁ r₀}
    (hDesc : IsAbsoluteMixedObstructionDescent (stableMapEquivariantChowStack Y T hT n β ρ) E A)
    (a : EdidinGrahamStablePair (K := ℂ) r j
      (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.chowDimension)
    (Z : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
    (hAss : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over))
        a.pair.torsorObject.π Z cover) :
    IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover
      (((stableMapEquivariantChowStack Y T hT n β ρ).comparisons j).mixedDM a)
      (a.mixed (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget (GTor(r))
        (stableMapEquivariantChowStack Y T hT n β ρ).stack
        (stableMapEquivariantChowStack Y T hT n β ρ).action)).baseAction)
      (A.stageBase a) (A.diagram.stage a) (A.stage a) := by
  exact ((hNat.2.2 j r₁ r₀ hRanks).2 A hDesc a).2 Z cover hAss

end HodgeAtoms

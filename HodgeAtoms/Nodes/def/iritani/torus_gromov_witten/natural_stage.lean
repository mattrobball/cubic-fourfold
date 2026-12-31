module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.mixedCone.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology.Singular CartesianMonoidalCategory
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- A rank-two stage cut out by the natural mixed obstruction theory at the standard pair. -/
def IsGeometricRankTwoStage
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X Y.over] [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G₂ ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [MulAction (Bool → ℂˣ) (ComplexPoint Y.over)]
    (stage : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint Y.over) s)
      (torusBorelApproximation Bool PUnit.{1} s)) : Prop :=
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin 2), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T' X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∃ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (r₁ r₀ : ℕ)
      (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons (M.chowDimension + 1)) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A),
      IsNaturalStableMapObstructionTheory Y T hT ρ n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      IsAbsoluteMixedObstructionDescent X E A ∧
        let a := mkStandardStablePair (k := ℂ) (r := 2) (M.chowDimension + 1)
          M.chowDimension (s + 1) (by omega)
        ∃ (hB : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) ((2 * s : ℕ) : ℤ))
          (H' : BehrendFantechiConeWitness ((X.comparisons (M.chowDimension + 1)).mixedDM a)
            hB (A.diagram.stage a) (A.stage a) r₁ r₀), HEq H' (H.stage a) ∧
          IsRankTwoStagePresentation Y T hT ρ n s β (M.chowDimension + 1) M.chowDimension
            (by omega) stage ((X.comparisons (M.chowDimension + 1)).mixedDM a)
            (a.mixed D.baseAction) hB (A.diagram.stage a) (A.stage a) r₁ r₀ H'

end HodgeAtoms

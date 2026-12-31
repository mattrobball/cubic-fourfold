module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The equivariant theory `E` on the stack of stable maps is the stable-map theory, with its
torus action: it is so absolutely, its two bundles have constant ranks, and its descent to every
mixed space is the stable-map theory of the associated bundle. -/
@[blueprint "is_natural_stable_map_obstruction_theory"]
def IsNaturalStableMapObstructionTheory (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford (GTor(r)) M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford (GTor(r)) base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    ∀ {act : DmStackGroupAction (G := (GTor(r)).X) M.X M.toBase}
      {actS : DmStackGroupAction (G := (GTor(r)).X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS},
      EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (GTor(r)).X.hom) → Prop := by
  intro X M base hS hGX hGS act actS m E
  let q := stackActionQuotientForget (GTor(r)) X.stack X.action
  let D := absoluteEdidinGrahamMixedSpaces q
  exact IsStableMapAbsoluteObstructionArrow Y n β (M := M) X.isDM.1 hS E.underlying ∧
    (∃ r₁ r₀ : ℕ, E.underlying.HasRanks r₁ r₀) ∧
    ∀ (j : ℤ) (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
      (∃ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀,
        IsAbsoluteMixedObstructionDescent X E A) ∧
      ∀ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀,
        IsAbsoluteMixedObstructionDescent X E A →
        ∀ a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension,
          letI := a.pair.torsorObject.act
          let actU := ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E)
          let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
          (∃ (Z : Over a.pair.quotient.left)
            (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
            IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover) ∧
          ∀ (Z : Over a.pair.quotient.left)
            (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
            IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover →
            IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
              (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a)

end HodgeAtoms

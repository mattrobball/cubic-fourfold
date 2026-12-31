module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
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

theorem IsNaturalStableMapObstructionTheory.absolute_arrow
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
    : IsStableMapAbsoluteObstructionArrow Y n β
      (M := (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver)
      (stableMapEquivariantChowStack Y T hT n β ρ).isDM.1
      (schemeStack_isDeligneMumford S).isAlgebraicStack E.underlying :=
  hNat.1

end HodgeAtoms

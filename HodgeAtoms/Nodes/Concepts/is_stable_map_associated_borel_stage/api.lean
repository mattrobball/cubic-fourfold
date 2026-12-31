module

public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The virtual dimension of a stage associated with a stable-map class is the difference of the
ranks of the obstruction theory. -/
theorem IsStableMapAssociatedBorelStage.v_eq
    {X : SmoothProjectiveComplexVariety} {T : Grp (Over S)} {hT : IsSplitTorusOver T}
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)] {ρ : G ⟶ T}
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)}
    {v d : ℤ} {a : EdidinGrahamStablePair (K := ℂ) 1 v d} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s)}
    {hM} {base : StackOver S} {smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)} {f} {E}
    {r₁ r₀ : ℕ} {H}
    (h : IsStableMapAssociatedBorelStage X T hT ρ n β a s stage hM base smooth f E r₁ r₀ H)
    (c : PUnit) : stage.v c = (r₀ : ℤ) - r₁ := by
  obtain ⟨-, _, _, _, _, _, _, _, _, -, -, -, -, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact congrArg (fun D : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s) => D.v c) h

end HodgeAtoms

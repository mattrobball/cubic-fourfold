module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.predicate
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_model
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.model_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Existence of the equivariant first Chern class of the tangent bundle. -/
@[blueprint "equivariant_tangent_chern_class_exists"]
theorem equivariantTangentChernClass_exists (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)]
    [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    ∃ c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2,
      IsEquivariantTangentChernClass Y c := by
  obtain ⟨U, B, V, π, q, coords, eB, eV, x, m, n, hM, hlift⟩ :=
    exists_admissible_model Y _action
  exact equivariantTangentChernClass_exists_of_model_comparison Y _action hM
    (equivariantTangentModel_comparison Y hM hlift)

/-- For an algebraic torus action on a smooth projective variety there is exactly one equivariant
first Chern class of the tangent bundle. -/
@[blueprint "equivariant_tangent_chern_class_exists_unique"]
theorem equivariantTangentChernClass_existsUnique (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)]
    [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    ∃! c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2,
      IsEquivariantTangentChernClass Y c := by
  obtain ⟨c, hc⟩ := equivariantTangentChernClass_exists Y _action
  exact ⟨c, hc, fun c' hc' => equivariantTangentChernClass_unique Y c' c hc' hc⟩

/-- The equivariant first Chern class `c₁^T(Y) ∈ H_T²(Y; ℂ)` of the tangent bundle of a smooth
projective variety with an algebraic torus action. -/
@[blueprint "equivariant_tangent_chern_class"]
def equivariantTangentChernClass (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)]
    [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2 :=
  (equivariantTangentChernClass_existsUnique Y action).choose

end HodgeAtoms

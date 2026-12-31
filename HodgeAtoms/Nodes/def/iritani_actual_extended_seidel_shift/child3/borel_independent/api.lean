module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- On the point `E.points (seidelMk k v y)`, the map `E.toBorel φ hφ` evaluates to the
balanced-product class of `(φ v, y)`. -/
theorem SeidelVariety.toBorel_apply_seidelMk {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (φ : C(SeidelVector, V[2]))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector),
      (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (v : SeidelVector) (y : ComplexPoint Y.over) :
    E.toBorel φ hφ (E.points (seidelMk k v y)) =
      TauCeti.BalancedProduct.mk ℂˣ (φ v) y := by
  let F := ComplexPoint Y.over
  unfold SeidelVariety.toBorel
  have happ (u : C(SeidelSpace k F, borelApproximation F 2)) (x : SeidelSpace k F) :
      TopCat.ofHom (u.comp ⟨E.points.symm, E.points.symm.continuous⟩) (E.points x) = u x :=
    congrArg u (E.points.symm_apply_apply x)
  erw [happ]
  rfl

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

/-! # The difference of two points of a torsor -/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {G W E : Over S} [GrpObj G] [ModObj G E]

/-- The difference of two points of a torsor over the same point of the base: the point of the
group that carries the first to the second. -/
noncomputable def torsorDiff (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z : Over S} (f₁ f₂ : Z ⟶ E) (hf : f₂ ≫ π = f₁ ≫ π) : Z ⟶ G :=
  (IsFppfGTorsor.existsUnique_smul_eq (G := G) π f₁ f₂ hf.symm).choose

/-- The difference carries the first point to the second. -/
theorem torsorDiff_smul (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z : Over S} (f₁ f₂ : Z ⟶ E) (hf : f₂ ≫ π = f₁ ≫ π) :
    torsorDiff (G := G) π f₁ f₂ hf • f₁ = f₂ :=
  (IsFppfGTorsor.existsUnique_smul_eq (G := G) π f₁ f₂ hf.symm).choose_spec.1

/-- A point of the group that carries the first point to the second is their difference. -/
theorem eq_torsorDiff (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z : Over S} (f₁ f₂ : Z ⟶ E) (hf : f₂ ≫ π = f₁ ≫ π)
    (g : Z ⟶ G) (hg : g • f₁ = f₂) : g = torsorDiff (G := G) π f₁ f₂ hf :=
  (IsFppfGTorsor.existsUnique_smul_eq (G := G) π f₁ f₂ hf.symm).choose_spec.2 g hg

/-- The difference of a point with itself is the unit. -/
theorem torsorDiff_self (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z : Over S} (f : Z ⟶ E) :
    torsorDiff (G := G) π f f rfl = 1 :=
  (eq_torsorDiff (G := G) π f f rfl 1 (one_smul _ f)).symm

/-- The differences of three points satisfy the cocycle identity. -/
theorem torsorDiff_mul (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z : Over S} (f₁ f₂ f₃ : Z ⟶ E) (h₁₂ : f₂ ≫ π = f₁ ≫ π)
    (h₂₃ : f₃ ≫ π = f₂ ≫ π) :
    torsorDiff (G := G) π f₂ f₃ h₂₃ * torsorDiff (G := G) π f₁ f₂ h₁₂ =
      torsorDiff (G := G) π f₁ f₃ (h₂₃.trans h₁₂) :=
  eq_torsorDiff (G := G) π f₁ f₃ _ _ ((mul_smul _ _ f₁).trans
    ((congrArg (torsorDiff (G := G) π f₂ f₃ h₂₃ • ·) (torsorDiff_smul (G := G) π f₁ f₂ h₁₂)).trans
      (torsorDiff_smul (G := G) π f₂ f₃ h₂₃)))

/-- The difference is compatible with change of the test object. -/
theorem comp_torsorDiff (π : E ⟶ W) [IsFppfGTorsor (G := G) π]
    {Z Z' : Over S} (u : Z' ⟶ Z) (f₁ f₂ : Z ⟶ E)
    (hf : f₂ ≫ π = f₁ ≫ π) :
    u ≫ torsorDiff (G := G) π f₁ f₂ hf = torsorDiff (G := G) π (u ≫ f₁) (u ≫ f₂)
      (by rw [Category.assoc, hf, Category.assoc]) :=
  eq_torsorDiff (G := G) π _ _ _ _ ((ModObj.comp_smul u _ _).symm.trans
    (congrArg (u ≫ ·) (torsorDiff_smul (G := G) π f₁ f₂ hf)))

end HodgeAtoms.Stack

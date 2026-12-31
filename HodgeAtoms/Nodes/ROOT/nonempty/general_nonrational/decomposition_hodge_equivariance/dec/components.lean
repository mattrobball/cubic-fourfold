module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

section

variable {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)

/-- The summand restrictions of `blowupDecompositionMap` at the underlying scheme level:
the base component `H^*(X(ℂ); ℚ) → H^*(Bl_Z X(ℂ); ℚ)` obtained by precomposing `dec` with
`LinearMap.inl`, and for each `l : Fin (r - 1)` the `l`-th center component
`H^*(Z(ℂ); ℚ) → H^*(Bl_Z X(ℂ); ℚ)` obtained by precomposing `dec` with `LinearMap.inr`
and `LinearMap.single`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components"]
def blowupDecompositionMapComponents :
    ((⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k : Type)) →ₗ[ℚ]
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) k : Type))) ×
    (Fin (r - 1) →
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k : Type)) →ₗ[ℚ]
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) k : Type))) :=
  let VZ := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k : Type)
  let dec := blowupDecompositionMap fX n r I hr hrn
  (dec ∘ₗ LinearMap.inl ℚ _ _,
    fun l => dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)

end

end HodgeAtoms

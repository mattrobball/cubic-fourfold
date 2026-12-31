module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical

namespace HodgeAtoms

/-- The weights of the moving part of the deformations of a constant section of the Seidel bundle of
weight `k`, for the one-parameter subgroup `(c₁, c₂)`: the two weights of the tangent lines of the
projective line at the marked points, and the weights at the two ends of the normal directions of
weight `k`. -/
@[blueprint "seidel_section_weight_set"]
def seidelSectionWeightSet (k c₁ c₂ : ℤ) : Finset ℤ :=
  {c₂, -c₂, k * c₁, k * c₁ - c₂}

/-- The bundles of the moving part of the deformations of the constant sections over a fixed
component with normal weight summands `V`: a trivial line for each tangent line of the projective
line at a marked point, and the normal summand of weight `k` at each end. -/
@[blueprint "seidel_section_bundle"]
def seidelSectionBundle {F : Scheme.{0}} {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F)
    (k c₁ c₂ : ℤ) (w : seidelSectionWeightSet k c₁ c₂) : FiniteLocallyFreeSheaf F :=
  if w.val = c₂ ∨ w.val = -c₂ then FiniteLocallyFreeSheaf.free F PUnit
  else if h : k ∈ W then V ⟨k, h⟩ else FiniteLocallyFreeSheaf.free F PEmpty

end HodgeAtoms

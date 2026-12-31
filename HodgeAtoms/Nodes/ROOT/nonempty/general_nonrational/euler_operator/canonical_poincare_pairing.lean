module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicTopology.Singular.CohomologyZero

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The canonical Poincaré pairing on `H^*(Y;C)` together with its
nondegeneracy proof. This is the chosen witness of `poincare_pairing`: the
unique complex bilinear form whose value on homogeneous classes is
`∫(α ∪ β)`, together with the left and right nondegeneracy given by the
existential. -/
@[blueprint "HodgeAtoms.canonicalPoincarePairing"]
noncomputable def canonicalPoincarePairing (Y : SmoothProjectiveComplexVariety) :
    Σ' B : LinearMap.BilinForm ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      B.Nondegenerate :=
  let Ndim := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension Ndim Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let p := poincare_pairing Ndim Y.over
  ⟨p.choose, ⟨p.choose_spec.2.2.2.2.1, p.choose_spec.2.2.2.2.2.1⟩⟩

end HodgeAtoms

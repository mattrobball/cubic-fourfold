module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section

open AlgebraicGeometry Opposite

noncomputable section

/-- The value of the ordered branch-difference component on a section of the normalization's
direct-image structure sheaf: evaluate at each of the two specified points, transport both
residues back along the specified residue-field equivalences, and subtract in the residue field
of the node. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child1"]
def nodalNormalizationBranchDifferenceValue
    (D Dtilde : Scheme) (nu : Dtilde ⟶ D) (q : D)
    (r₀ r₁ : Dtilde) (hr₀ : nu r₀ = q) (hr₁ : nu r₁ = q)
    (e₀ : D.residueField q ≃+* Dtilde.residueField r₀)
    (e₁ : D.residueField q ≃+* Dtilde.residueField r₁)
    {U : D.Opens} (hq : q ∈ U)
    (s : Γ((Scheme.Modules.pushforward nu).obj
      (SheafOfModules.unit Dtilde.ringCatSheaf), U)) : D.residueField q := by
  have hr₀U : r₀ ∈ nu ⁻¹ᵁ U := by
    change nu r₀ ∈ U
    rw [hr₀]
    exact hq
  have hr₁U : r₁ ∈ nu ⁻¹ᵁ U := by
    change nu r₁ ∈ U
    rw [hr₁]
    exact hq
  exact e₀.symm (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U s) -
    e₁.symm (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U s)

end

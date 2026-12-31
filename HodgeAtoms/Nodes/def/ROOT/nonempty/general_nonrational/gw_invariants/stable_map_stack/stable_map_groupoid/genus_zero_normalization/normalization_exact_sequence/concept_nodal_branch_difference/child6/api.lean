module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child2
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild3
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild4

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- On an open containing the node, the branch-difference component sends a section to the
ordered difference of its two residue values. -/
@[blueprint "branch_difference_component_app"]
theorem nodalNormalizationBranchDifferenceComponent_app
    (Y D : Scheme.{u}) (f : Y ⟶ D) (q : D) (y₀ y₁ : Y) (hy₀ : f y₀ = q) (hy₁ : f y₁ = q)
    (h₀ : Function.Bijective (((D.residueFieldCongr hy₀).inv ≫ f.residueFieldMap y₀).hom))
    (h₁ : Function.Bijective (((D.residueFieldCongr hy₁).inv ≫ f.residueFieldMap y₁).hom))
    {U : D.Opens} (hq : q ∈ U)
    (s : Γ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf), U)) :
    D.skyscraperResidueFieldEquiv q hq
        ((nodalNormalizationBranchDifferenceComponent Y D f q y₀ y₁ hy₀ hy₁ h₀ h₁).app U s) =
      nodalNormalizationBranchDifferenceValue D Y f q y₀ y₁ hy₀ hy₁
        (RingEquiv.ofBijective (((D.residueFieldCongr hy₀).inv ≫ f.residueFieldMap y₀).hom) h₀)
        (RingEquiv.ofBijective (((D.residueFieldCongr hy₁).inv ≫ f.residueFieldMap y₁).hom) h₁)
        hq s := by
  rw [← AddEquiv.eq_symm_apply]
  unfold nodalNormalizationBranchDifferenceComponent
  dsimp only [Scheme.Modules.Hom.app]
  have key {M N : D.Modules} (φ : (Scheme.Modules.toPresheafOfModules D).obj M ⟶
      (Scheme.Modules.toPresheafOfModules D).obj N) (V : (D.Opens)ᵒᵖ) :
      ((Scheme.Modules.fullyFaithfulToPresheafOfModules (X := D)).preimage φ).val.app V =
        φ.app V := rfl
  rw [key]
  simp only [hq, dite_true]
  rfl

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch_public.concept_normalization_branch

public section

open CategoryTheory AlgebraicGeometry

/-- Identify a normalization branch with the corresponding point in the fibre subtype. -/
def «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch».equivSubtype
    {X D : Scheme} (g : X ⟶ D) [QuasiCompact g] [QuasiSeparated g] (q : D) :
    «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q ≃ {r : g.normalization // g.fromNormalization r = q} :=
  Equiv.refl _

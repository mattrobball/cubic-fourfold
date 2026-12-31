module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_public.isProjective_pullback_snd
public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Projective/BaseChange.lean, Apache-2.0
/-- Projectivity is preserved by precomposition with an isomorphism. -/
theorem isProjective_comp_iso {A B S : Scheme} (e : A ≅ B) {h : B ⟶ S}
    (hh : IsProjective h) : IsProjective (e.hom ≫ h) := by
  obtain ⟨P⟩ := hh.nonempty_presentation
  exact ⟨⟨
    { ambientDimension := P.ambientDimension
      immersion := e.hom ≫ P.immersion
      isClosedImmersion := by
        let _ := P.isClosedImmersion
        infer_instance
      immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }
  ⟩⟩

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0

/-- Each projective morphism remains projective after base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change"]
theorem isProjective_pullback_fst
    {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S) :
    (IsProjective f → IsProjective (Limits.pullback.snd f g)) ∧
      (IsProjective g → IsProjective (Limits.pullback.fst f g)) := by
  constructor
  · intro hf
    exact isProjective_pullback_snd g hf
  · intro hg
    have h := isProjective_pullback_snd f hg
    have hsym : Limits.pullback.fst f g =
        (Limits.pullbackSymmetry f g).hom ≫ Limits.pullback.snd g f :=
      (Limits.pullbackSymmetry_hom_comp_snd f g).symm
    rw [hsym]
    exact isProjective_comp_iso _ h
end HodgeAtoms

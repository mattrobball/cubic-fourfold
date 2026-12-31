module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0
/-- Projective space over `T`, base changed along `g : S ⟶ T`, is projective space over `S`. -/
noncomputable def projectiveSpaceBaseChangeIso {S T : Scheme} (n : ℕ) (g : S ⟶ T) :
    Limits.pullback (ProjectiveSpace.toBase (Fin (n + 1)) T) g ≅
      ProjectiveSpace (Fin (n + 1)) S :=
  (Limits.pullbackSymmetry
      (Limits.pullback.fst (Limits.terminal.from T) (Limits.terminal.from _)) g).trans
    ((Limits.pullbackRightPullbackFstIso
        (Limits.terminal.from T) (Limits.terminal.from _) g).trans
      (Limits.pullback.congrHom (terminal.comp_from g) rfl))

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0
/-- The identification `ℙⁿ_T ×_T S ≅ ℙⁿ_S` is compatible with the two structure morphisms
down to `S`. -/
theorem projectiveSpaceBaseChangeIso_hom_over {S T : Scheme} (n : ℕ) (g : S ⟶ T) :
    (projectiveSpaceBaseChangeIso n g).hom ≫ ProjectiveSpace.toBase (Fin (n + 1)) S =
      Limits.pullback.snd (ProjectiveSpace.toBase (Fin (n + 1)) T) g := by
  show ((Limits.pullbackSymmetry
      (Limits.pullback.fst (Limits.terminal.from T) (Limits.terminal.from _)) g).hom ≫
    (Limits.pullbackRightPullbackFstIso (Limits.terminal.from T) (Limits.terminal.from _) g).hom ≫
    (Limits.pullback.congrHom (terminal.comp_from g) rfl).hom) ≫
      Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _) =
    Limits.pullback.snd
      (Limits.pullback.fst (Limits.terminal.from T) (Limits.terminal.from _)) g
  simp only [Category.assoc, Limits.pullback.congrHom_hom,
    Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id,
    Limits.pullbackRightPullbackFstIso_hom_fst, Limits.pullbackSymmetry_hom_comp_fst]

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0
/-- A closed immersion into `ℙⁿ_S ×_S T` whose second projection is `f` makes `f` projective. -/
theorem isProjective_of_closedImmersion_pullback {A T S : Scheme} {f : A ⟶ T} {n : ℕ}
    {g : T ⟶ S} (k : A ⟶ Limits.pullback (ProjectiveSpace.toBase (Fin (n + 1)) S) g)
    [IsClosedImmersion k]
    (hk : k ≫ Limits.pullback.snd (ProjectiveSpace.toBase (Fin (n + 1)) S) g = f) :
    IsProjective f :=
  ⟨⟨{ ambientDimension := n
      immersion := k ≫ (projectiveSpaceBaseChangeIso n g).hom
      isClosedImmersion := inferInstance
      immersion_toBase := by
        rw [Category.assoc, projectiveSpaceBaseChangeIso_hom_over, hk] }⟩⟩

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Projective/BaseChange.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0

end HodgeAtoms

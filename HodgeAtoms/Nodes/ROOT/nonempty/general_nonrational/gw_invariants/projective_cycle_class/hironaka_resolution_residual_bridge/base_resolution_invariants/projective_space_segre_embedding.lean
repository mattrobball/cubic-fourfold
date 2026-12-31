module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.SegreProdIso.Main
public section

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

namespace HodgeAtoms

@[blueprint "projective_space_segre_embedding"]
theorem projectiveSpace_segreEmbedding (Z : Scheme) (d m : ℕ) :
    ∃ n : ℕ,
      ∃ e : pullback (ProjectiveSpace.toBase (Fin (d + 1)) Z)
          (ProjectiveSpace.toBase (Fin (m + 1)) Z) ⟶
          ProjectiveSpace (Fin (n + 1)) Z,
        IsClosedImmersion e ∧
          e ≫ ProjectiveSpace.toBase (Fin (n + 1)) Z =
            pullback.fst (ProjectiveSpace.toBase (Fin (d + 1)) Z)
              (ProjectiveSpace.toBase (Fin (m + 1)) Z) ≫
              ProjectiveSpace.toBase (Fin (d + 1)) Z := by
  obtain ⟨e, he, hcomm⟩ :=
    Stacks.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding d m Z
  exact ⟨d * m + d + m, e, he, hcomm⟩

end HodgeAtoms

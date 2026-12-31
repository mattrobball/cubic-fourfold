module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_over_projective_space_product_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_segre_embedding

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "projective_space_projective_space_projection_projective"]
theorem projectiveSpace_projectiveSpace_projection_projective
    (Z : Scheme) (d m : ℕ) :
    IsProjective
      (ProjectiveSpace.toBase (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) ≫
        ProjectiveSpace.toBase (Fin (m + 1)) Z) := by
  obtain ⟨e, he⟩ := projectiveSpace_over_projectiveSpace_product_iso Z d m
  obtain ⟨n, j, hj, hjcomm⟩ := projectiveSpace_segreEmbedding Z d m
  have heClosed : IsClosedImmersion e.hom := by infer_instance
  have hcomm :
      e.hom ≫ j ≫ ProjectiveSpace.toBase (Fin (n + 1)) Z =
        ProjectiveSpace.toBase (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) ≫
          ProjectiveSpace.toBase (Fin (m + 1)) Z := by
    calc
      e.hom ≫ j ≫ ProjectiveSpace.toBase (Fin (n + 1)) Z =
          e.hom ≫ (j ≫ ProjectiveSpace.toBase (Fin (n + 1)) Z) := by
            simp
      _ = e.hom ≫
          (pullback.fst (ProjectiveSpace.toBase (Fin (d + 1)) Z)
            (ProjectiveSpace.toBase (Fin (m + 1)) Z) ≫
            ProjectiveSpace.toBase (Fin (d + 1)) Z) := by rw [hjcomm]
      _ = _ := he
  refine ⟨⟨
    { ambientDimension := n
      immersion := e.hom ≫ j
      isClosedImmersion := by
        let _ := heClosed
        let _ := hj
        infer_instance
      immersion_toBase := hcomm }⟩⟩

end HodgeAtoms

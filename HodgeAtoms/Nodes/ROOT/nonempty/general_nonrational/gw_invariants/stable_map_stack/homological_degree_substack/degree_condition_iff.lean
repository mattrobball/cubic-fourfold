module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_comparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The all-pullbacks degree condition agrees with membership in the degree object property
defined by the descended affine-chart locus. -/
@[blueprint "gw_homological_degree_condition_iff"]
theorem homologicalDegreeSubstackCondition_iff
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (S : Over (Spec (.of ℂ)))
    (xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) :
    homologicalDegreeSubstackCondition Y sY n S xi gamma ↔
      (markedMapDegreeObjectProperty sY n gamma).prop (LocallyDiscrete.mk (op S)) xi := by
  obtain ⟨loci, -, -, -, hLoc, -⟩ := arbitraryBaseDescentGlues Y sY n S xi
  have hCanonical : markedMapDescendedDegreeOpen sY n S xi gamma = loci gamma := by
    have chartAgreement (W : S.left.Opens) (hW : IsAffineOpen W) :
        let U := Over.mk (W.ι ≫ S.hom)
        let i : U ⟶ S := Over.homMk W.ι rfl
        ∀ (m : FiniteTypeModelData sY n U
            (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj xi)),
          letI := m.finiteType.1
          m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta gamma =
            W.ι ⁻¹ᵁ (loci gamma) := by
      intro U i m
      exact TopologicalSpace.Opens.ext (hLoc U i hW gamma m)
    unfold markedMapDescendedDegreeOpen
    apply le_antisymm
    · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
      rw [chartAgreement W hW m]
      exact Scheme.Hom.image_preimage_le _ _
    · intro x hx
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset hx
      let U := Over.mk (W.ι ≫ S.hom)
      let i : U ⟶ S := Over.homMk W.ι rfl
      obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S xi gamma U i).1 hW
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hW, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
      rw [chartAgreement W hW m]
      exact W.mem_ι_image_iff.mpr (show (⟨x, hxW⟩ : W) ∈ W.ι ⁻¹ᵁ loci gamma from hx)
  change homologicalDegreeSubstackCondition Y sY n S xi gamma ↔
    markedMapDescendedDegreeOpen sY n S xi gamma = ⊤
  rw [hCanonical]
  exact (arbitraryBaseDescentComparisons Y sY n S xi loci hLoc).2.2.2.2 gamma

end HodgeAtoms.Stack

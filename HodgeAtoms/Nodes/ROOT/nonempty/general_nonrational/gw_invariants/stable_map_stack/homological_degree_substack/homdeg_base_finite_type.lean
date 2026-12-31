module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- On a finite-type base the descended degree condition agrees with the finite-type degree open. -/
@[blueprint "homdeg_base_finite_type"]
theorem homdeg_base_finite_type
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    (∀ (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] β,
      (degree β).prop (LocallyDiscrete.mk (op S)) =
        (fun ξ => finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n S ξ β = ⊤)) := by
  dsimp only
  intro S hLocallyFiniteType hQuasiCompact β
  funext ξ
  apply propext
  letI : IsIntegral Y.scheme := Y.isIntegral
  letI : Smooth Y.structureMap := Y.smooth
  letI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  letI : ConnectedSpace Y.scheme := inferInstance
  obtain ⟨loci, -, -, -, hLoc, -⟩ :=
    arbitraryBaseDescentGlues Y.scheme Y.structureMap n S ξ
  have hCanonical :
      markedMapDescendedDegreeOpen Y.structureMap n S ξ β =
        finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n S ξ β := by
    have chartAgreement (W : S.left.Opens) (hW : IsAffineOpen W) :
        let U := Over.mk (W.ι ≫ S.hom)
        let i : U ⟶ S := Over.homMk W.ι rfl
        ∀ (m : FiniteTypeModelData Y.structureMap n U
            (((markedMapSlicePseudofunctor Y.structureMap n).map i.op.toLoc).toFunctor.obj ξ)),
          letI := m.finiteType.1
          m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β =
            W.ι ⁻¹ᵁ loci β := by
      intro U i m
      letI := m.finiteType.1
      exact TopologicalSpace.Opens.ext (hLoc U i hW β m)
    have hDescended :
        markedMapDescendedDegreeOpen Y.structureMap n S ξ β = loci β := by
      unfold markedMapDescendedDegreeOpen
      apply le_antisymm
      · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
        rw [chartAgreement W hW m]
        exact Scheme.Hom.image_preimage_le _ _
      · intro x hx
        obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset hx
        let U := Over.mk (W.ι ≫ S.hom)
        let i : U ⟶ S := Over.homMk W.ι rfl
        obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n S ξ β U i).1 hW
        refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, ?_⟩
        refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hW, ?_⟩
        refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
        rw [chartAgreement W hW m]
        exact W.mem_ι_image_iff.mpr
          (show (⟨x, hxW⟩ : W) ∈ W.ι ⁻¹ᵁ loci β from hx)
    exact hDescended.trans
      (arbitraryBaseDescentComparisonsFiniteType Y.scheme Y.structureMap n S ξ loci hLoc β)
  change markedMapDescendedDegreeOpen Y.structureMap n S ξ β = ⊤ ↔ _
  rw [hCanonical]

end HodgeAtoms.Stack

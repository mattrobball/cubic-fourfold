module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition_degree

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

@[blueprint "homdeg_base_loci_partition"]
theorem homdeg_base_loci_partition
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      (∀ γ, IsOpenImmersion (U γ).ι ∧ IsClosedImmersion (U γ).ι ∧
        let Sγ := Over.mk ((U γ).ι ≫ S.hom)
        let j : Sγ ⟶ S := Over.homMk (U γ).ι rfl
        (degree γ).prop (LocallyDiscrete.mk (op Sγ)) ((F.map j.op.toLoc).toFunctor.obj ξ)) ∧
      Pairwise (fun γ δ => Disjoint ((U γ : S.left.Opens) : Set S.left) (U δ : Set S.left)) ∧
      (⋃ γ, (U γ : Set S.left)) = Set.univ := by
  dsimp only
  intro S ξ
  letI : IsIntegral Y.scheme := Y.isIntegral
  letI : ConnectedSpace Y.scheme := inferInstance
  letI : Smooth Y.structureMap := Y.smooth
  letI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨loci, hClosed, hDisjoint, hCover, hModels, hRestrict⟩ :=
    HodgeAtoms.arbitraryBaseDescentGlues Y.scheme Y.structureMap n S ξ
  have hEq : ∀ γ, markedMapDescendedDegreeOpen Y.structureMap n S ξ γ = loci γ := by
    intro γ
    have chartAgreement (W : S.left.Opens) (hW : IsAffineOpen W) :
        let U₀ := Over.mk (W.ι ≫ S.hom)
        let i : U₀ ⟶ S := Over.homMk W.ι rfl
        ∀ (m : FiniteTypeModelData Y.structureMap n U₀
            (((markedMapSlicePseudofunctor Y.structureMap n).map i.op.toLoc).toFunctor.obj ξ)),
          letI := m.finiteType.1
          m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta γ =
            W.ι ⁻¹ᵁ loci γ := by
      intro U₀ i m
      letI := m.finiteType.1
      exact TopologicalSpace.Opens.ext (hModels U₀ i hW γ m)
    unfold markedMapDescendedDegreeOpen
    apply le_antisymm
    · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
      rw [chartAgreement W hW m]
      exact Scheme.Hom.image_preimage_le _ _
    · intro x hx
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset hx
      let U₀ := Over.mk (W.ι ≫ S.hom)
      let i : U₀ ⟶ S := Over.homMk W.ι rfl
      obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n S ξ γ U₀ i).1 hW
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hW, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
      rw [chartAgreement W hW m]
      exact W.mem_ι_image_iff.mpr
        (show (⟨x, hxW⟩ : W) ∈ W.ι ⁻¹ᵁ loci γ from hx)
  refine ⟨?_, ?_, ?_⟩
  · intro γ
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [AlgebraicGeometry.IsClosedImmersion.iff_isPreimmersion]
      refine ⟨inferInstance, ?_⟩
      rw [AlgebraicGeometry.Scheme.Opens.range_ι, hEq γ]
      exact hClosed γ
    · exact homdeg_base_loci_partition_degree Y n S ξ γ
  · intro γ δ hne
    rw [hEq γ, hEq δ]
    exact hDisjoint γ δ hne
  · calc
      (⋃ γ, (markedMapDescendedDegreeOpen Y.structureMap n S ξ γ : Set S.left)) =
          ⋃ γ, (loci γ : Set S.left) := by
        apply Set.iUnion_congr
        intro γ
        exact congrArg (fun V : S.left.Opens => (V : Set S.left)) (hEq γ)
      _ = Set.univ := hCover

end HodgeAtoms.Stack

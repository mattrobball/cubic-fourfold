module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- On a finite-type base, a marked map whose complex fibres all have class β
has descended degree-β open equal to the whole base. Each affine chart may use
the original map as its finite-type model. -/
theorem descendedDegreeOpen_top_of_fibreDegree {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    (n : ℕ) (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (h : ∀ s : ComplexPoint T, markedMapFibreDegree Y sY n
      (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ) = β) :
    markedMapDescendedDegreeOpen sY n T ξ β = ⊤ := by
  have hall : finiteTypeHomologicalDegreeOpen Y sY n T ξ β = ⊤ := by
    apply top_unique
    intro t _
    change t ∈ (finiteTypeHomologicalDegreeOpen Y sY n T ξ β : Set T.left)
    rw [coe_finiteTypeHomologicalDegreeOpen, mem_markedMapDegreeLocus_iff]
    exact ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, fun s _ => h s⟩
  rw [markedMapDescendedDegreeOpen_def]
  apply top_unique
  intro t _
  obtain ⟨U, hU, ht, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := t) (U := ⊤) (by simp)
  let V := Over.mk (U.ι ≫ T.hom)
  let i : V ⟶ T := Over.homMk U.ι rfl
  let m : FiniteTypeModelData sY n V
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ) :=
    { T := T
      finiteType := ⟨inferInstance, inferInstance⟩
      eta := ξ
      phi := i
      theta := Iso.refl _ }
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨U, ?_⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hU, ?_⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
  change t ∈ U.ι ''ᵁ (U.ι ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n T ξ β)
  rw [hall]
  exact U.mem_ι_image_iff.mpr (by
    change (⟨t, ht⟩ : ↑U) ∈ U.ι ⁻¹ᵁ (⊤ : T.left.Opens)
    exact Set.mem_univ _)

end HodgeAtoms.Stack

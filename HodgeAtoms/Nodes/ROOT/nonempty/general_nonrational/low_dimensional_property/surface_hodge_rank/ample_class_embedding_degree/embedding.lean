module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.closedSubscheme_projectiveSpace_topologicalKrullDim_le
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.embedding_degree.embedding"]
theorem ampleEmbeddingDegree_embedding
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2) :
    ∃ (N : ℕ), 2 ≤ N ∧
      ∃ (i : S.over ⟶ (standardProjectiveO1 N).1)
        (hI : IsClosedImmersion i.left), True := by
  obtain ⟨P⟩ := (inferInstance : IsProjective S.structureMap).nonempty_presentation
  have hP : IsClosedImmersion P.immersion := P.isClosedImmersion
  let N : ℕ := P.ambientDimension
  let e := standardProjectiveComparison N
  let ι : S.scheme ⟶ (standardProjectiveO1 N).1.left := P.immersion ≫ e.inv
  have hι : IsClosedImmersion ι := by
    dsimp [ι]
    infer_instance
  have hcmp : e.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)) =
      (standardProjectiveO1 N).1.hom := by
    have h1 : e.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (N + 1)) ℂ := IsPullback.isoPullback_hom_fst _
    have hProj : (standardProjectiveO1 N).1.hom = Proj.projToSpec (Fin (N + 1)) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  have hbase : ι ≫ (standardProjectiveO1 N).1.hom = S.structureMap := by
    rw [show ι = P.immersion ≫ e.inv from rfl, Category.assoc, ← hcmp, Iso.inv_hom_id_assoc]
    exact P.immersion_toBase
  have hne : Nonempty S.scheme := inferInstance
  obtain ⟨m, hm, hkrull⟩ :=
    @closedSubscheme_projectiveSpace_topologicalKrullDim_le ℂ _ N S.scheme ι hι hne
  have hdimm : TopologicalSpace.dim S.scheme = m := by
    rw [TopologicalSpace.dim, hkrull]
    simp
  have hN : 2 ≤ N := by
    have hm2 : m = 2 := by rw [← hdimm, hd]
    exact hm2 ▸ hm
  let i : S.over ⟶ (standardProjectiveO1 N).1 := Over.homMk ι hbase
  have hI : IsClosedImmersion i.left := by
    simpa [i] using hι
  exact ⟨N, hN, i, hI, trivial⟩

end HodgeAtoms

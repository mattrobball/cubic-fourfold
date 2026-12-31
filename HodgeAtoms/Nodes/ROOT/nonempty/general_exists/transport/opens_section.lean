module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

public section

open TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A map into the tangent bundle of an open subset `U` of a normed space is of class `C^n` when its
base point and its vector are functions of class `C^n`. -/
@[blueprint "nl_contMDiff_tangentBundle_opens"]
theorem contMDiff_tangentBundle_opens_mk {V EN HN N : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : WithTop ℕ∞}
    {U : Opens V} {g : N → U} {W : N → V} (hg : ContMDiff J 𝓘(ℝ, V) n (fun q => (g q : V)))
    (hW : ContMDiff J 𝓘(ℝ, V) n W) :
    ContMDiff J 𝓘(ℝ, V).tangent n (fun q => (⟨g q, W q⟩ : TangentBundle 𝓘(ℝ, V) U)) := by
  intro q
  refine TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff.mpr ?_
  have h := hg.prodMk hW
  rw [chartedSpaceSelf_prod] at h
  exact ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, V))).comp h) q

end HodgeAtoms

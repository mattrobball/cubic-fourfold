module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.RingTheory.Finiteness.Defs

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.finite_simplicial_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.geometric_complex_triangulation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

public section

open CategoryTheory

namespace HodgeAtoms

/-- The integral singular homology of a compact Hausdorff space charted over `ℂ^d`
is finitely generated in each degree (Hatcher, *Algebraic Topology*, Corollaries A.8 and A.9). -/
@[blueprint "compact_integral_homology"]
theorem compact_integral_homology_finite
    {d : ℕ} (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (Fin d → ℂ) T] :
    ∀ k : ℕ, Module.Finite ℤ
      ↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of T) k) := by
  intro k
  -- Real dimension `2d`: `ℂ^d` is linearly homeomorphic to Euclidean space `ℝ^{2d}`.
  let nReal : ℕ := 2 * d
  let eCLM : (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin nReal) :=
    ContinuousLinearEquiv.ofFinrankEq <| by
      rw [finrank_euclideanSpace_fin, finrank_real_of_complex, Module.finrank_fin_fun]
  let eChart : OpenPartialHomeomorph (Fin d → ℂ) (EuclideanSpace ℝ (Fin nReal)) :=
    eCLM.toHomeomorph.toOpenPartialHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin nReal)) (Fin d → ℂ) :=
    { atlas := {eChart}
      chartAt := fun _ => eChart
      mem_chart_source := fun _ => by simp [eChart, Homeomorph.toOpenPartialHomeomorph]
      chart_mem_atlas := fun _ => by simp }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin nReal)) T :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin nReal)) (Fin d → ℂ) T
  have _ : SecondCountableTopology T :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin nReal)) T
  -- Hatcher A.9: a compact topological manifold is a retract of a finite simplicial complex.
  obtain ⟨_n, K, hK, i, hi, r, hr, hrI⟩ :=
    exists_finiteSimplicialRetract_topological (d := nReal) T
  obtain ⟨L, _, hLfin, _, eK, _⟩ :=
    exists_realization_homeomorph_geometricSimplicialComplex K hK
  have _ : Finite (TauCeti.SetLike.Face L) := hLfin
  have _ : TauCeti.FiniteCWType (AbstractSimplicialComplex.Realization L) := inferInstance
  have _ : TauCeti.FiniteCWType K.space := eK.symm.finiteCWType
  -- The inclusion of the retract splits on singular homology.
  let iTop : TopCat.of T ⟶ TopCat.of K.space := TopCat.ofHom ⟨i, hi⟩
  let rTop : TopCat.of K.space ⟶ TopCat.of T := TopCat.ofHom ⟨r, hr⟩
  have hcat : iTop ≫ rTop = 𝟙 (TopCat.of T) := by
    ext x
    simp only [iTop, rTop]
    exact congrFun hrI x
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)
  have _ : Module.Finite ℤ (F.obj (TopCat.of K.space)) :=
    TauCeti.finite_singularHomology_of_finiteCWType K.space (ModuleCat.of ℤ ℤ) k
  have hsplit : F.map iTop ≫ F.map rTop = 𝟙 (F.obj (TopCat.of T)) := by
    rw [← CategoryTheory.Functor.map_comp, hcat, CategoryTheory.Functor.map_id]
  have hinj : Function.Injective (F.map iTop).hom := by
    refine Function.LeftInverse.injective (g := (F.map rTop).hom) ?_
    intro x
    have h3 : (F.map iTop ≫ F.map rTop).hom x = x := by
      rw [hsplit]
      simp [ModuleCat.hom_id]
    rw [ModuleCat.hom_comp] at h3
    simpa using h3
  exact Module.Finite.of_injective (F.map iTop).hom hinj

end HodgeAtoms

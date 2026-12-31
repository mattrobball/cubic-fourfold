module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.finite_simplicial_retract
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.finite_simplicial_homology
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite dimensional rational homology of a compact topological manifold

Rational singular homology of a compact Hausdorff topological manifold (locally homeomorphic to
`ℝ^d`; no smooth structure) is finite dimensional in every degree.

Proof route (Hatcher, *Algebraic Topology*, Cor. A.8 and Cor. A.9): `T` is a retract of the
space of a finite geometric simplicial complex `K`
(`HodgeAtoms.exists_finiteSimplicialRetract`; second countability of `T` follows from
compactness and the charts), so `H_n(T; ℚ)` embeds in `H_n(|K|; ℚ)`, which is finite
dimensional (`HodgeAtoms.finiteDimensional_singularHomology_of_finiteSimplicialComplex`).
The finite simplicial complex is placed in a lifted Euclidean space in the
same universe `u` as `T`, so no universe change remains.
-/

public section

open CategoryTheory

universe u

/-- Rational singular homology in every degree of a compact Hausdorff topological manifold,
locally homeomorphic to `ℝ^d`, is finite dimensional over `ℚ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness"]
theorem HodgeAtoms.finiteDimensional_singularHomology_of_compactTopologicalManifold
    {d : ℕ} (n : ℕ) (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] :
    FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T)).homology n) := by
  haveI : SigmaCompactSpace T := inferInstance
  haveI : SecondCountableTopology T :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) T
  obtain ⟨m, K, hK, i, hi, r, hr, hrI⟩ :=
    HodgeAtoms.exists_finiteSimplicialRetract_topological (d := d) T
  haveI : FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of K.space)).homology n) :=
    HodgeAtoms.finiteDimensional_singularHomology_of_finiteSimplicialComplex_topological K hK n
  let iTop : TopCat.of T ⟶ TopCat.of K.space := TopCat.ofHom ⟨i, hi⟩
  let rTop : TopCat.of K.space ⟶ TopCat.of T := TopCat.ofHom ⟨r, hr⟩
  have hcat : iTop ≫ rTop = 𝟙 (TopCat.of T) := by
    ext x
    have h2 : r (i x) = x := by simpa using congrFun hrI x
    exact h2
  let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))
  have hchain : F.map iTop ≫ F.map rTop = 𝟙 (F.obj (TopCat.of T)) := by
    rw [← CategoryTheory.Functor.map_comp, hcat, CategoryTheory.Functor.map_id]
  have hhom : HomologicalComplex.homologyMap (F.map iTop) n ≫
      HomologicalComplex.homologyMap (F.map rTop) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, hchain, HomologicalComplex.homologyMap_id]
  have hinj : Function.Injective (HomologicalComplex.homologyMap (F.map iTop) n).hom := by
    apply Function.LeftInverse.injective
      (g := (HomologicalComplex.homologyMap (F.map rTop) n).hom)
    intro x
    have h3 : (HomologicalComplex.homologyMap (F.map iTop) n ≫
        HomologicalComplex.homologyMap (F.map rTop) n).hom x = x := by
      rw [hhom]
      simp [ModuleCat.hom_id]
    rw [ModuleCat.hom_comp] at h3
    simpa using h3
  exact FiniteDimensional.of_injective _ hinj

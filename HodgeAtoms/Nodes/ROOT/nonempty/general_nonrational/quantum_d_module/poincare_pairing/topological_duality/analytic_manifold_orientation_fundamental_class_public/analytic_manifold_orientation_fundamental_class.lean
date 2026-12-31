module

public meta import HodgeAtoms.Blueprint.Attr
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Complex points of a smooth projective variety: orientation and fundamental class

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, that is (as in
the rest of the project) an integral scheme, smooth of relative dimension `N` and projective over
`ℂ`, and let `X = Y(ℂ)` with its analytic topology (HodgeConjecture's `ComplexPoint`). The main
theorem says four things. First, `X` is a compact connected Hausdorff second countable complex
manifold of dimension `N`. Second, every change between holomorphic charts has positive real
Jacobian determinant (the squared absolute value of its complex determinant), so the ordered real
coordinates `x_1, y_1, ..., x_N, y_N` orient `X`. Third, for every holomorphic chart `φ` at `y`,
`n ↦ n • o_{φ,y}` is a bijection from `ℤ` onto `H_{2N}(X, X ∖ {y}; ℤ)`, where `o_{φ,y}` is the
chart class `chartLocalClass` of the sibling node `integral_complex_fundamental_class`: the
orientation identifies the local group with `ℤ`. Fourth, there is a unique class in `H_{2N}(X; ℤ)`
restricting to `o_{φ,y}` at every point and for every holomorphic chart; this is the sibling
theorem.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms



/-- Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and let
`X = Y(ℂ)`. Then `X` is a compact connected Hausdorff second countable complex manifold of
dimension `N`; every change between holomorphic charts of `X` has positive real Jacobian
determinant, so the complex charts orient the underlying real `2N`-manifold; for every holomorphic
chart `φ` at `y` the map `n ↦ n • o_{φ,y}` is a bijection from `ℤ` onto `H_{2N}(X, X ∖ {y}; ℤ)`; and
there is exactly one class in `H_{2N}(X; ℤ)` whose image in `H_{2N}(X, X ∖ {y}; ℤ)` is `o_{φ,y}`
for every `y` and every holomorphic chart `φ` at `y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class"]
theorem analytic_manifold_orientation_fundamental_class (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] :
    (CompactSpace (AlgebraicGeometry.ComplexPoint Y) ∧
      ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) ∧
      T2Space (AlgebraicGeometry.ComplexPoint Y) ∧
      SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) ∧
      IsManifold 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y)) ∧
    (∀ φ ψ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin N → ℂ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
      ∀ w ∈ φ.target ∩ φ.symm ⁻¹' ψ.source,
        0 < LinearMap.det ((fderiv ℝ (ψ ∘ φ.symm) w : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) :
          (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ))) ∧
    (∀ (y : AlgebraicGeometry.ComplexPoint Y)
      (φ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
      ∀ hy : y ∈ φ.source, Function.Bijective (fun n : ℤ => n • chartLocalClass N φ y hy)) ∧
    ∃! c : Homology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N),
      ∀ (y : AlgebraicGeometry.ComplexPoint Y)
        (φ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin N → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom c =
            chartLocalClass N φ y hy := by
  have hsmooth := AlgebraicGeometry.SmoothOfRelativeDimension.smooth N Y.hom
  have hcompact := AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y)
  have ht2 := AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := Y)
  have hsecond : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  have hNoetherian : AlgebraicGeometry.IsNoetherian Y.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective Y
  have hLocallyNoetherian : AlgebraicGeometry.IsLocallyNoetherian Y.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
      (X := Y.left) (self := hNoetherian)
  have hQuasiSeparated : QuasiSeparatedSpace Y.left :=
    @AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace Y.left hLocallyNoetherian
  have hConnected : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    @AlgebraicGeometry.ComplexPoint.connectedSpace Y inferInstance inferInstance
      hQuasiSeparated
  refine ⟨⟨hcompact, hConnected, ht2, hsecond, inferInstance⟩, ?_,
    fun y φ _ hy => chartLocalClass_zsmul_bijective N φ y hy, integral_complex_fundamental_class N Y⟩
  intro φ ψ hφ hψ w hw
  have hmem := StructureGroupoid.compatible_of_mem_maximalAtlas hφ hψ
  unfold contDiffGroupoid at hmem
  rw [mem_groupoid_of_pregroupoid] at hmem
  obtain ⟨h1, h2⟩ := hmem
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.range_id, Set.inter_univ, Set.preimage_id] at h1 h2
  set e := φ.symm ≫ₕ ψ with he
  have hwe : w ∈ e.source := by
    simpa [he, OpenPartialHomeomorph.trans_source] using hw
  have hdiff : DifferentiableAt ℂ e w :=
    (h1.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hwe)
  have hdiff' : DifferentiableAt ℂ e.symm (e w) :=
    (h2.differentiableOn (by simp)).differentiableAt
      (e.symm.open_source.mem_nhds (e.map_source hwe))
  have hcomp := hdiff'.hasFDerivAt.comp w hdiff.hasFDerivAt
  have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℂ (Fin N → ℂ)) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq (e.eventually_left_inverse hwe)
  have hmul : LinearMap.det (fderiv ℂ e.symm (e w) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) *
      LinearMap.det (fderiv ℂ e w : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) = 1 := by
    rw [← LinearMap.det_comp]
    change LinearMap.det (((fderiv ℂ e.symm (e w)).comp (fderiv ℂ e w) : _ →L[ℂ] _) :
      (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) = 1
    rw [hcomp.unique hid]
    simp
  have hne := right_ne_zero_of_mul_eq_one hmul
  have hℝ : fderiv ℝ (ψ ∘ φ.symm) w = (fderiv ℂ e w).restrictScalars ℝ :=
    hdiff.fderiv_restrictScalars ℝ
  have hcoe : (((fderiv ℂ e w).restrictScalars ℝ : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) :
      (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ)) = LinearMap.restrictScalars ℝ
        (fderiv ℂ e w : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) := rfl
  rw [hℝ, hcoe, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hne

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.support
public import Hironaka.AnalyticSpace.Manifold.Defs
public import Hironaka.AnalyticSpace.ClosedSubspace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.Homeomorph.Lemmas

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Unique homeomorphism from the Hironaka closed subspace cut out by `J^an` to the complex
points of `J.subscheme`, commuting with the two closed embeddings into `P(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.homeomorph"]
theorem closed_subscheme_quotient_descent_homeomorph (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let Jan : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    ∃! e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z,
      ∀ q, Point.map ιZ (e q) = ιQ.1.base q := by
  intro S₀ Y M ambient Jan Q ιQ Z ιZ
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hbase : ∀ q : Q.toLocallyRingedSpace.toTopCat, ιQ.1.base q = q.1 :=
    fun q => rfl
  have hfemb : Topology.IsEmbedding (fun q => ιQ.1.base q) := by
    have hfun : (fun q => ιQ.1.base q) = Subtype.val := funext hbase
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal
  haveI : IsClosedImmersion (Over.Hom.left ιZ) :=
    inferInstanceAs (IsClosedImmersion J.subschemeι)
  have hgemb : Topology.IsEmbedding (Point.map ιZ) :=
    (AlgebraicGeometry.ComplexPoint.isClosedEmbedding_map_of_closedImmersion
      ιZ).isEmbedding
  have hrange : Set.range (fun q => ιQ.1.base q) = Set.range (Point.map ιZ) := by
    have hr1 : Set.range (fun q => ιQ.1.base q) = Jan.support := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        change ιQ.1.base q ∈ Jan.support
        rw [hbase q]
        exact q.2
      · intro hz
        exact ⟨⟨z, hz⟩, hbase ⟨z, hz⟩⟩
    have hr2 : Set.range (Point.map ιZ) = Jan.support := by
      rw [AlgebraicGeometry.ComplexPoint.range_map_of_closedImmersion]
      ext z
      simp only [Set.mem_setOf_eq]
      have hι : ιZ.left = J.subschemeι := rfl
      rw [hι, J.range_subschemeι]
      exact (closed_subscheme_quotient_descent_support N J hJ z).symm
    rw [hr1, hr2]
  let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
    hfemb.toHomeomorph.trans
      ((Homeomorph.setCongr hrange).trans hgemb.toHomeomorph.symm)
  have hcomm : ∀ q, Point.map ιZ (e q) = ιQ.1.base q := by
    intro q
    have h2 : hgemb.toHomeomorph (e q) =
        Homeomorph.setCongr hrange (hfemb.toHomeomorph q) := by
      show hgemb.toHomeomorph
          (hgemb.toHomeomorph.symm
            (Homeomorph.setCongr hrange (hfemb.toHomeomorph q))) = _
      exact Homeomorph.apply_symm_apply _ _
    have hval := congrArg Subtype.val h2
    rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at hval
    refine hval.trans ?_
    show (hfemb.toHomeomorph q).1 = ιQ.1.base q
    exact Topology.IsEmbedding.toHomeomorph_apply_coe hfemb q
  refine ⟨e, hcomm, ?_⟩
  intro e' he'
  apply Homeomorph.ext
  intro q
  exact hgemb.injective ((he' q).trans (hcomm q).symm)

/-- The canonical homeomorphism from the Hironaka closed subspace cut out by `J^an` to the
complex points of `J.subscheme`, as a sealed definition. -/
noncomputable def closedSubschemeQuotientDescentHomeomorph (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let Jan : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
  Classical.choose (closed_subscheme_quotient_descent_homeomorph N J hJ)

/-- The sealed canonical homeomorphism commutes with the two closed embeddings into `P(ℂ)`. -/
theorem closedSubschemeQuotientDescentHomeomorph_comm (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let Jan : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    ∀ q, Point.map ιZ (closedSubschemeQuotientDescentHomeomorph N J hJ q) =
      ιQ.1.base q :=
  (Classical.choose_spec (closed_subscheme_quotient_descent_homeomorph N J hJ)).1

/-- The sealed canonical homeomorphism is the unique homeomorphism commuting with the two
closed embeddings into `P(ℂ)`. -/
theorem closedSubschemeQuotientDescentHomeomorph_unique (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let Jan : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    ∀ e' : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z,
      (∀ q, Point.map ιZ (e' q) = ιQ.1.base q) →
      e' = closedSubschemeQuotientDescentHomeomorph N J hJ :=
  fun e' he' =>
    (Classical.choose_spec (closed_subscheme_quotient_descent_homeomorph N J hJ)).2 e' he'

end HodgeAtoms

end

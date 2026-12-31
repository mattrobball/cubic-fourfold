module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenInjectiveResolution
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_evaluation
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_extension
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_kappa_ext

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Contractible chart-ball basis for the singular augmentation quasi-isomorphism. -/
theorem cechDeRham_total_sheafKappa_contractibleBasis {n : ℕ} (Y : Type)
    [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    ∀ (x : TopCat.of Y) (V : Opens (TopCat.of Y)), x ∈ V →
      ∃ W : Opens (TopCat.of Y), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V := by
  intro x V hxV
  let ch := chartAt (Fin n → ℂ) (x : Y)
  have hx : (x : Y) ∈ ch.source := mem_chart_source _ _
  have hU : ch.target ∩ ch.symm ⁻¹' (V : Set Y) ∈ nhds (ch x) := by
    refine Filter.inter_mem (ch.open_target.mem_nhds (ch.map_source hx)) ?_
    refine ch.continuousAt_symm (ch.map_source hx) ?_
    rw [ch.left_inv hx]
    exact V.isOpen.mem_nhds hxV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsub : Metric.ball (ch x) r ⊆ ch.target := fun y hy ↦ (hball hy).1
  refine ⟨⟨ch.symm '' Metric.ball (ch x) r,
    ch.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub⟩,
    ⟨ch x, Metric.mem_ball_self hr, ch.left_inv hx⟩, ?_, ?_⟩
  · exact (ch.symm.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mp
      ((convex_ball (ch x) r).contractibleSpace (Metric.nonempty_ball.mpr hr))
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2

theorem cechDeRham_total_sheafKappa {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (R : CategoryTheory.InjectiveResolution
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)))
    (t : AlgebraicTopology.Singular.singularCochainSheafComplex ℤ (TopCat.of Y) ⟶
      R.cocomplex)
    (ht : AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
        (TopCat.of Y) ≫ t = R.ι)
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ
      (TopCat.of Y)).cycles 2) :
    (Classical.choose (mathlib_sheaf_h_derived_sections
        (Opens.grothendieckTopology (TopCat.of Y))
        CategoryTheory.Limits.isTerminalTop))
        (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2
        (SheafSingular.singularToConstantSheafCohomology n Y 2
          ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
            (TopCat.of Y)).homologyπ 2 c))
      = (cechToSheafCohomologyComparison_globalSections_homology_iso
          (TopCat.of Y) R 2).hom
          (HomologicalComplex.homologyMap
            ((((CategoryTheory.evaluation (Opens (TopCat.of Y))ᵒᵖ
                AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
              (ComplexShape.up ℕ)).map
              (((CategoryTheory.sheafToPresheaf
                (Opens.grothendieckTopology (TopCat.of Y))
                AddCommGrpCat.{0}).mapHomologicalComplex
                (ComplexShape.up ℕ)).map t)) 2
            (HomologicalComplex.homologyMap
              (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ
                (TopCat.of Y)) 2
              (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ
                (TopCat.of Y) 2
                ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
                  (TopCat.of Y)).homologyπ 2 c)))) := by
  classical
  have hXbasis := cechDeRham_total_sheafKappa_contractibleBasis (n := n) Y
  obtain ⟨z, hz, hext⟩ := cechDeRham_total_sheafKappa_extStep (n := n) Y R t ht c hXbasis
  have h := cechDeRham_sheafEvaluation (TopCat.of Y) R
    (HomologicalComplex.extendMap t ComplexShape.embeddingUpNat)
    (SheafSingular.singularToConstantSheafCohomology n Y 2
      ((AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).homologyπ 2 c))
    z _ hz hext
  refine h.trans ?_
  exact cechDeRham_globalExtension (TopCat.of Y) R t 2
    (HomologicalComplex.homologyMap
      (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ (TopCat.of Y)) 2
      (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ (TopCat.of Y) 2
        ((AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).homologyπ 2 c)))

end HodgeAtoms

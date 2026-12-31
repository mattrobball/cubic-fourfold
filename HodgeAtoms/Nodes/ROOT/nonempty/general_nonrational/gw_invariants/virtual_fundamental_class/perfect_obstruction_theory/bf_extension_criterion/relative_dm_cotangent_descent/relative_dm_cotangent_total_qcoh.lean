module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_space_etale_qc_of_cartesian_degreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_homology_cartesian_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_cotangent_slice_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_homology_cartesian_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_cech_level_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_degree_restr_slice_qcoh

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The source Čech diagram of a compatible presentation. -/
local notation "DiagramX" X:max hX:max a:max =>
  representedSmoothCech X (IsDeligneMumford.isAlgebraicStack hX) a

/-- The structure sheaf of the total small étale site of the Čech presentation. -/
local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf (DiagramX X hX a)

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Every cohomology sheaf of the cotangent complex of the induced map of total Čech
sites is quasi-coherent on the total small étale ringed site of the source presentation. -/
@[blueprint "relative_dm_cotangent_total_qcoh"]
theorem relativeDmCotangentTotal_cohomology_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))] :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    ∀ i : ℤ, SheafOfModules.isQuasicoherent (CechRing X hX A.source)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K) := by
  intro cellF d K
  intro j
  let D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    representedSmoothCech X (IsDeligneMumford.isAlgebraicStack hX) A.source
  let N := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
    (ringedToposCotangentComplex.{u + 1} (Ringed d))
  -- The degree restriction is the cohomology of the level cotangent complex.
  have hrestr : ∀ k : SemiSimplexCategoryᵒᵖ,
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj N).IsQuasicoherent := by
    intro k
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
    letI := derivedSheafLocallySmall (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor))
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    obtain ⟨e⟩ := relativeDmCotangentTotal_homology_degree A hX hS j k
    have hqc_level : SheafOfModules.isQuasicoherent (ringCatSheaf
          (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
          (ringedToposCotangentComplex.{u + 1}
            (inducedEtaleRingedToposMorphism
              (show (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
                (ofAlgSpace ((representedSmoothCech S hS A.base).obj k)).toSchPseudofunctor
                from SpaceMap (d.app k))
              (algebraicSpace_isDeligneMumford _)
              (algebraicSpace_isDeligneMumford _)))) :=
      relativeDmCotangentCechLevel_cotangent_isQuasicoherent A hX hS j k
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor))).prop_of_iso
      e.symm hqc_level
  -- The face base-change maps control the counit on the entire slice.
  -- Abstract isomorphisms of the degree modules would not suffice here.
  have hdeg : ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent :=
    fun n V => simplicialDegreeRestrSlice_isQuasicoherent N n V (hrestr n)
      (by
        obtain ⟨hc, p, adj, hi⟩ := simplicialCotangent_slice_counit d n V (by
          intro k φ hn hk
          exact relativeDmCotangentTotal_homology_face A hX hS φ)
        exact ⟨hc, p, adj, hi j⟩)
  have hcharts : ∀ ⦃m n : SemiSimplexCategoryᵒᵖ⦄ (_φ : n ⟶ m)
      (_V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor),
      ∃ (V' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V')).IsQuasicoherent := by
    intro m n _φ _V
    exact ⟨identityChart (D.obj n), hdeg n _⟩
  exact simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise
    (D := D) N hdeg hcharts

end HodgeAtoms.Stack

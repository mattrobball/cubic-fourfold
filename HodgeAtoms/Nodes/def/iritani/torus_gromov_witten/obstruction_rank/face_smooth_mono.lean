module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.smooth_mono.scheme_descent
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.smooth_mono.atlas_descent
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Transitivity for a smooth map of algebraic spaces is injective on the
pulled back relative differentials on the small étale site. -/
theorem algSpaceEtaleDifferentials_smoothMono
    {X Y Z : AlgSpace.{u}} (r : X ⟶ Y) (s : Y ⟶ Z) (hr : smoothSpaceHom r) :
    ∃ d, DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford X)
      (SpaceMap s) (SpaceMap (r ≫ s)) (SpaceMap r) d ∧ Mono d := by
  have hX := algebraicSpace_isDeligneMumford X
  have hY := algebraicSpace_isDeligneMumford Y
  have hZ := algebraicSpace_isDeligneMumford Z
  let rm : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y) := SpaceMap r
  let sm : StackInGroupoids.Hom (ofAlgSpace Y) (ofAlgSpace Z) := SpaceMap s
  let rsm : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Z) := SpaceMap (r ≫ s)
  have hcell_eq : rm.vcomp sm = rsm.vcomp (SpaceMap (𝟙 Z)) :=
    (ofPresheafHom_comp_algSpace (A := X) (B := Y) (C := Z) r.hom s.hom).symm.trans
      ((congrArg ofPresheafHom (Category.comp_id (r ≫ s).hom).symm).trans
        (ofPresheafHom_comp_algSpace (A := X) (B := Z) (C := Z)
          (r ≫ s).hom (InducedCategory.Hom.hom (𝟙 Z))))
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace X).toSchPseudofunctor) (G := (ofAlgSpace Z).toSchPseudofunctor))
      (rm.vcomp sm) (rsm.vcomp (SpaceMap (𝟙 Z))) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace X).toSchPseudofunctor) (G := (ofAlgSpace Z).toSchPseudofunctor))
      _ _ hcell_eq
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare hZ hY hZ hX sm rsm rm (SpaceMap (𝟙 Z)) cell
  obtain ⟨U, V, W, YW, ψ, χ, hψSm, a, haAtlas, b, c, pr1, pr2, hPB, b₀, hb₀Et,
    hsq1, hsq2, hb₀1, hb₀2⟩ := exists_etaleAtlas_smooth_scheme_triple r s hr
  let _ : Smooth ψ := hψSm
  obtain ⟨dUV, hdUV, hMonoUV⟩ := scheme_algSpaceEtaleDifferentials_smoothMono ψ χ
  have hMonoPull := dmRelativeDifferential_smoothMono_of_etaleChartSquare
    r s (AlgSpace.ofScheme.map ψ) (AlgSpace.ofScheme.map χ)
    (ObjectProperty.homMk a) b (ObjectProperty.homMk c)
    hsq1 hsq2 pr1 pr2 hPB b₀ hb₀Et hb₀1 hb₀2 hd hdUV
  exact ⟨d, hd, mono_of_etaleAtlas_dmModulePullback X a haAtlas d hMonoPull⟩

end HodgeAtoms.Stack

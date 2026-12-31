module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautologicalEpi

/-- The canonical isomorphism `f^* 𝒪_{P(D)}(1) ≅ 𝒪_{P(D')}(1)` for an epimorphism
`φ : (pullback (𝟙 T)) D ⟶ D'`. -/
def schemeTautologicalO1_id_epi {T : Scheme.{u}}
    (D D' : QuasicoherentSheaf T)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ⟶ D'.obj) [Epi φ] :
    (InvertibleSheaf.pullback
      (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        D.obj D'.obj D.property D'.property φ ‹Epi φ›)).obj
        (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' :=
  (schemeTautologicalO1_exists_isTautSquare (𝟙 T) D D' φ).choose

/-- `schemeTautologicalO1_id_epi` makes the square of degree-one quotients commute. -/
theorem schemeTautologicalO1_id_epi_spec {T : Scheme.{u}}
    (D D' : QuasicoherentSheaf T)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ⟶ D'.obj) [Epi φ] :
    IsTautSquare (S := (Scheme.Modules.projectiveBundle (D.obj : T.Modules)))
      (S' := (Scheme.Modules.projectiveBundle (D'.obj : T.Modules))) (𝟙 T)
      (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property φ
        ‹Epi φ›)
      (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))
      (Scheme.Modules.projectiveBundleπ (D'.obj : T.Modules))
      (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 T) D.obj D'.obj φ)
      D.obj D'.obj (schemeTautologicalO1 D) (schemeTautologicalO1 D') φ
      (schemeQuasicoherentDegreeOneQuotient D) (schemeQuasicoherentDegreeOneQuotient D')
      (schemeTautologicalO1_id_epi D D' φ) :=
  (schemeTautologicalO1_exists_isTautSquare (𝟙 T) D D' φ).choose_spec

/-- Dual of `schemeTautologicalO1_id_epi`: canonical isomorphism `f^* 𝒪_{P(D)}(-1) ≅ 𝒪_{P(D')}(-1)`
for an epimorphism `φ : (pullback (𝟙 T)) D ⟶ D'`. -/
def schemeTautologicalLine_id_epi {T : Scheme.{u}}
    (D D' : QuasicoherentSheaf T)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ⟶ D'.obj) [Epi φ] :
    (FiniteLocallyFreeSheaf.pullback
      (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        D.obj D'.obj D.property D'.property φ inferInstance)).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') :=
  let f := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
    D.obj D'.obj D.property D'.property φ inferInstance
  let O1D : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
  let O1D' : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
  have h1 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) = O1D.dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D)
  have h2 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') = O1D'.dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D')
  have h3 : (FiniteLocallyFreeSheaf.pullback f).obj O1D =
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)) := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1) ≪≫
    FiniteLocallyFreeSheaf.pullbackDualIso f O1D ≪≫
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso
      ((eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
        (schemeTautologicalO1_id_epi D D' φ)).op)).symm ≪≫
    (eqToIso h2).symm

/-- Unfolding equation for `schemeTautologicalLine_id_epi`: it is the dual of
`schemeTautologicalO1_id_epi`, transported along the line/O(1) dual identifications. -/
theorem schemeTautologicalLine_id_epi_eq {T : Scheme.{u}} (D D' : QuasicoherentSheaf T)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ⟶ D'.obj) [Epi φ]
    (h1 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)).dual)
    (h2 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')).dual)
    (h3 : (FiniteLocallyFreeSheaf.pullback
        (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property φ
          inferInstance)).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        ((InvertibleSheaf.pullback
          (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property φ
            inferInstance)).obj (schemeTautologicalO1 D))) :
    schemeTautologicalLine_id_epi D D' φ =
      (FiniteLocallyFreeSheaf.pullback
          (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property φ
            inferInstance)).mapIso (eqToIso h1) ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso
          (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property φ
            inferInstance)
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          ((eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
            (schemeTautologicalO1_id_epi D D' φ)).op)).symm ≪≫
        (eqToIso h2).symm := by
  dsimp only [schemeTautologicalLine_id_epi]

end SchemeTautologicalEpi


end HodgeAtoms.Stack

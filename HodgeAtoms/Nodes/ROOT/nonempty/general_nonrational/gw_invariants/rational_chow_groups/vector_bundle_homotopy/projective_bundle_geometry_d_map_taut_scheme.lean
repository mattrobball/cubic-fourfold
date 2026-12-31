module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section TautologicalCompatibility

/-- The underlying module of `dualQuasicoherent E` is the dual module `E.obj ⟹ 𝒪`. -/
theorem dualQuasicoherent_obj {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) :
    (dualQuasicoherent E).obj = (ihom E.obj).obj (𝟙_ T.Modules) :=
  rfl

theorem finiteLocallyFree_pullbackDualIso_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (E : FiniteLocallyFreeSheaf Y) :
    (finiteLocallyFreePullbackCongr h E.dual).hom ≫ (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (finiteLocallyFreePullbackCongr h E).inv.op := by
  subst h
  have hr : (finiteLocallyFreePullbackCongr (rfl : f = f) E.dual).hom = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]
  have hr' : (finiteLocallyFreePullbackCongr (rfl : f = f) E).inv = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]
  rw [hr, hr', op_id]
  have hf : FiniteLocallyFreeSheaf.dualFunctor.map
        (𝟙 (Opposite.op ((FiniteLocallyFreeSheaf.pullback f).obj E))) =
      𝟙 ((FiniteLocallyFreeSheaf.pullback f).obj E).dual :=
    FiniteLocallyFreeSheaf.dualFunctor.map_id _
  rw [hf, Category.id_comp]
  exact (Category.comp_id (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom).symm

/-- Transport of the composition comparison across an equality of module objects is
natural in the object: the two ways of rewriting the object before or after applying
`pullbackComp` and `pullbackCongr` agree. -/
private theorem pullbackComp_congr_eqToHom_natural {A B C : Scheme.{u}}
    (f : A ⟶ B) (h : B ⟶ C) (c : A ⟶ C) (hc : f ≫ h = c)
    {N' N : C.Modules} (hN : N' = N) {Z : A.Modules}
    (g : (Scheme.Modules.pullback c).obj N ⟶ Z) :
    (Scheme.Modules.pullbackComp f h).hom.app N' ≫
        (Scheme.Modules.pullbackCongr hc).hom.app N' ≫
        eqToHom (congrArg (Scheme.Modules.pullback c).obj hN) ≫ g =
      eqToHom (congrArg ((Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback f).obj) hN) ≫
        (Scheme.Modules.pullbackComp f h).hom.app N ≫
        (Scheme.Modules.pullbackCongr hc).hom.app N ≫ g := by
  subst hN
  simp

theorem finiteLocallyFree_pullbackComp_congr_assoc {A B C D : Scheme.{u}}
    (f : A ⟶ B) (h : B ⟶ C) (k : C ⟶ D)
    (c : A ⟶ C) (hc : f ≫ h = c) (d : B ⟶ D) (hd : h ≫ k = d) (e : A ⟶ D) (he : c ≫ k = e)
    (E : FiniteLocallyFreeSheaf D) :
    (FiniteLocallyFreeSheaf.pullback f).map
        ((FiniteLocallyFreeSheaf.pullbackComp h k).hom.app E ≫
          (finiteLocallyFreePullbackCongr hd E).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackComp f d).hom.app E ≫
      (finiteLocallyFreePullbackCongr
        (show f ≫ d = e by rw [← hd, ← hc, Category.assoc] at *; exact he) E).hom =
    ((FiniteLocallyFreeSheaf.pullbackComp f h).hom.app ((FiniteLocallyFreeSheaf.pullback k).obj E) ≫
        (finiteLocallyFreePullbackCongr hc ((FiniteLocallyFreeSheaf.pullback k).obj E)).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackComp c k).hom.app E ≫
      (finiteLocallyFreePullbackCongr he E).hom := by
  apply ObjectProperty.hom_ext
  have hM := Stacks.Modules.pullbackComp_congr_assoc f h k c hc d hd e he E.obj
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, finiteLocallyFreePullbackCongr,
    ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom, Iso.app_hom,
    ObjectProperty.homMk_hom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [pullbackComp_congr_eqToHom_natural f h c hc
    (FiniteLocallyFreeSheaf.pullback_obj_obj k E)]
  simp only [eqToHom_trans_assoc]
  simp only [Functor.map_comp, Category.assoc] at hM
  rw [reassoc_of% hM]

theorem finiteLocallyFree_pullbackCongr_trans {X Y : Scheme.{u}} {f g h : X ⟶ Y}
    (h1 : f = g) (h2 : g = h) (E : FiniteLocallyFreeSheaf Y) :
    (finiteLocallyFreePullbackCongr h1 E).hom ≫ (finiteLocallyFreePullbackCongr h2 E).hom =
      (finiteLocallyFreePullbackCongr (h1.trans h2) E).hom := by
  subst h1; subst h2
  apply ObjectProperty.hom_ext
  simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]

theorem finiteLocallyFree_pullbackCongr_naturality {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) {E F : FiniteLocallyFreeSheaf Y} (u : E ⟶ F) :
    (FiniteLocallyFreeSheaf.pullback f).map u ≫ (finiteLocallyFreePullbackCongr h F).hom =
      (finiteLocallyFreePullbackCongr h E).hom ≫ (FiniteLocallyFreeSheaf.pullback g).map u := by
  subst h
  apply ObjectProperty.hom_ext
  simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]

end TautologicalCompatibility

end HodgeAtoms.Stack

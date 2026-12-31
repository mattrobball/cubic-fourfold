module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat_dual

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section TautologicalCompatibility

/-- Tautological inclusion compatibility over `𝟙 T` with all schemes, maps, line bundles and
inclusions free. -/
theorem schemeTautInclCompat_generic {T S S' : Scheme.{u}}
    (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (O1 L : InvertibleSheaf S) (O1' L' : InvertibleSheaf S')
    (h1eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1).dual)
    (h2eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L' =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1').dual)
    (i : (InvertibleSheaf.pullback f).obj O1 ≅ O1')
    (h3 : (FiniteLocallyFreeSheaf.pullback f).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj O1))
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj O1)
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj O1')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (heLine : eLine = (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1eq) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).op).symm ≪≫
      (eqToIso h2eq).symm)
    (hq : ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E.dual ≪≫
          finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
          (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullback f).map qE ≫
        (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).hom =
      (FiniteLocallyFreeSheaf.pullback π').map
        ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
            FiniteLocallyFreeSheaf.dualFunctor.map θ.op :
          (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual) ≫ qE')
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (ht : ((eqToIso h1eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))
          (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) qE.op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = t)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (ht' : ((eqToIso h2eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1'))
          (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E'.dual)) qE'.op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E') = t') :
    eLine.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
      (Scheme.Modules.pullback f).map t ≫
      (Scheme.Modules.pullbackComp f π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
      (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) =
    t' ≫ (Scheme.Modules.pullback π').map θ.hom := by
  have hαP := schemeTautDualCompat_alpha E f π π' hsq
    ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E) rfl
    ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E.dual ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E.dual) rfl
    ((FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)) rfl
    ((FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)) rfl
  have hP1ψ := schemeTautDualCompat_pullback E E' θ π'
    ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
      FiniteLocallyFreeSheaf.dualFunctor.map θ.op) rfl
    ((FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)) rfl
  have hFLF := schemeTautInclCompat_core E E' θ f π π'
    ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj O1')
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L')
    h1eq h2eq qE qE' (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i)
    ((eqToIso h1eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))
        (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) qE.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv) rfl
    ((eqToIso h2eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1'))
        (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E'.dual)) qE'.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv) rfl
    ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E)
    ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E.dual ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E.dual)
    ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
      FiniteLocallyFreeSheaf.dualFunctor.map θ.op)
    eLine heLine
    ((FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E))
    ((FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)) rfl
    hq hαP hP1ψ
  have hFLF_hom := congrArg (fun m => m.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E))
    hFLF
  have h1 : eLine.inv.hom ≫
        ((FiniteLocallyFreeSheaf.pullback f).map ((eqToIso h1eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))
        (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) qE.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv)).hom ≫
        (((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E).inv).hom ≫
        ((FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E) =
      eLine.inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
        (Scheme.Modules.pullback f).map t ≫
        (Scheme.Modules.pullbackComp f π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app E.obj ≫
        (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) := by
    rw [← ht]
    simp only [Iso.trans_inv, Iso.symm_inv, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, finiteLocallyFreePullbackCongr_eq_eqToIso,
      eqToIso.inv, eqToIso.hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
      ObjectProperty.eqToHom_hom, Scheme.Modules.pullbackCongr, eqToHom_app, Functor.map_comp,
      eqToHom_map, Iso.app_inv, Iso.app_hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.comp_id]
  have h2 : (((eqToIso h2eq).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1'))
        (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E'.dual)) qE'.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv) ≫ (FiniteLocallyFreeSheaf.pullback π').map θ).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E) =
      t' ≫ (Scheme.Modules.pullback π').map θ.hom := by
    rw [← ht']
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have h4 := hFLF_hom.trans h2
  exact h1.symm.trans (by
    simpa only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc] using h4)

end TautologicalCompatibility

end HodgeAtoms.Stack

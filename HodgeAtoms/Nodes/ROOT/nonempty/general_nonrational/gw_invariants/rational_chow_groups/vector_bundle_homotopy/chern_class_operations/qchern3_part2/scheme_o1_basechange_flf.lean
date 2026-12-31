module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_o1_basechange_flf_aux
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The finite locally free form of the characteristic equation for the scheme
tautological `O(1)` base-change isomorphism: the canonical identification `β` of pulled-back
dual test modules, followed by the pulled-back degree-one quotient and the `O(1)` base-change
isomorphism, equals the pullback of the dual test-module isomorphism followed by the
degree-one quotient. -/
@[blueprint "scheme_o1_basechange_flf"]
theorem schemeTautologicalO1BaseChange_flf
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (ε : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g := (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    let O1 : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
    let O1' : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
    let φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
        schemeTautologicalO1 D' :=
      schemeTautologicalO1BaseChange g D D' e
    let quot : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1 :=
      ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
        schemeDegreeOneQuotient E)
    let quot' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1' :=
      ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫
        schemeDegreeOneQuotient E')
    let eFLF : (FiniteLocallyFreeSheaf.pullback g).obj E.dual ≅ E'.dual :=
      FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm
    let h3 : (FiniteLocallyFreeSheaf.pullback f).obj O1 =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)) := by
      apply ObjectProperty.FullSubcategory.ext
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
      exact (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
    let φFLF : (FiniteLocallyFreeSheaf.pullback f).obj O1 ≅ O1' :=
      eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ
    let β : (FiniteLocallyFreeSheaf.pullback π').obj ((FiniteLocallyFreeSheaf.pullback g).obj E.dual) ≅
        (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) :=
      (FiniteLocallyFreeSheaf.pullbackComp π' g).app E.dual ≪≫
        finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
        ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).symm
    β.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map quot ≫ φFLF.hom =
      (FiniteLocallyFreeSheaf.pullback π').map eFLF.hom ≫ quot' := by
  intro D D' e f π π' hsq O1 O1' φ quot quot' eFLF h3 φFLF β
  apply ObjectProperty.hom_ext
  have h1 := schemeO1BaseChange_flf_part1 g E E' ε
  rw [h1]
  have he_hom : e.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫ eFLF.hom.hom := rfl
  have h2 : (Scheme.Modules.pullbackComp π' g).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback f).map
          (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E)) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f
          (schemeTautologicalO1 (dualQuasicoherent E))).symm ≫
        φ.hom.hom =
      (Scheme.Modules.pullback π').map e.hom ≫
        schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E') :=
    schemeO1BaseChange_flf_aux2 g E E' ε
  simp only [he_hom, Functor.map_comp, eqToHom_map, eqToHom_refl, Category.assoc,
    Category.id_comp] at h2
  simp only [quot', SheafOfModules.comp_val, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    ObjectProperty.homMk_hom, Functor.map_comp, schemeDegreeOneQuotient_eq_quasicoherent,
    eqToHom_trans_assoc, eqToHom_refl, Category.assoc, Category.id_comp, Category.comp_id]
  refine Eq.trans (congrArg (fun η => eqToHom _ ≫ η) h2) ?_
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
end HodgeAtoms.Stack

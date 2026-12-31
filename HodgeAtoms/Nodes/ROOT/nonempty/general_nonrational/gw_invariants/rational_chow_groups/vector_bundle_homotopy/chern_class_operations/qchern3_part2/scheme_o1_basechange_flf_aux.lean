module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Normalization of the left-hand side of `schemeTautologicalO1BaseChange_flf`:
expanding the finite locally free pullback comparisons gives the Mathlib pullback
comparisons on underlying modules, with the degree-one quotient unfolded. -/
@[blueprint "scheme_o1_basechange_flf_part1"]
theorem schemeO1BaseChange_flf_part1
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
    let pc1proof : ((FiniteLocallyFreeSheaf.pullback g ⋙
        FiniteLocallyFreeSheaf.pullback π').obj E.dual).obj =
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback π').obj E.dual.obj :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj π' ((FiniteLocallyFreeSheaf.pullback g).obj E.dual)).trans
      (congrArg (Scheme.Modules.pullback π').obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual))
    let pb3scongrproof : (Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback f).obj E.dual.obj =
        (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback π).obj E.dual.obj) := by
      simp only [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
    let h3conjproof : (Scheme.Modules.pullback f).obj (schemeTautologicalO1 D).obj =
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D))).obj :=
      (FiniteLocallyFreeSheaf.pullback_obj_obj f O1).symm.trans (congrArg (fun X => X.obj) h3)
    (β.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map quot ≫ φFLF.hom).hom =
    eqToHom pc1proof ≫
      (Scheme.Modules.pullbackComp π' g).hom.app E.dual.obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (π' ≫ g) E.dual).symm ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (π' ≫ g) E.dual) ≫
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ π) E.dual).symm ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ π) E.dual) ≫
      (Scheme.Modules.pullbackComp f π).inv.app E.dual.obj ≫
      eqToHom pb3scongrproof ≫
      (Scheme.Modules.pullback f).map (schemeDegreeOneQuotient E) ≫
      eqToHom h3conjproof ≫ φ.hom.hom := by
  intro D D' e f π π' hsq O1 O1' φ quot quot' eFLF h3 φFLF β pc1proof pb3scongrproof h3conjproof
  have hsymm : ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).symm.hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ π) E.dual) ≫
        (Scheme.Modules.pullbackComp f π).inv.app E.dual.obj ≫
        eqToHom (show (Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback f).obj E.dual.obj =
          ((FiniteLocallyFreeSheaf.pullback π ⋙ FiniteLocallyFreeSheaf.pullback f).obj E.dual).obj by
            simp only [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) :=
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom f π E.dual
  have hsymm2 : ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).inv.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ π) E.dual) ≫
        (Scheme.Modules.pullbackComp f π).inv.app E.dual.obj ≫
        eqToHom (show (Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback f).obj E.dual.obj =
          ((FiniteLocallyFreeSheaf.pullback π ⋙ FiniteLocallyFreeSheaf.pullback f).obj E.dual).obj by
            simp only [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) := by
    simpa only [Iso.symm_hom] using hsymm
  simp only [β, φFLF, quot, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    ObjectProperty.isoMk_hom, Iso.trans_hom, Functor.mapIso_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    finiteLocallyFreePullbackCongr, Iso.app_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
    eqToHom_refl, Category.assoc, Category.id_comp, Category.comp_id,
    ObjectProperty.eqToHom_hom, InvertibleSheaf.toFiniteLocallyFree, hsymm2, ObjectProperty.ιOfLE_map, Functor.map_id, Iso.symm_hom, Functor.map_comp, eqToHom_map, hsymm,
    FiniteLocallyFreeSheaf.pullback_obj_obj, Functor.comp_obj, dualQuasicoherent,
    FiniteLocallyFreeSheaf.toQuasicoherent, pc1proof, pb3scongrproof, h3conjproof]
  try exact congrArg (· ≫ _) (eqToHom_refl _ _)


/-- Auxiliary form of the characteristic equation with explicit quotient composites. -/
@[blueprint "scheme_o1_basechange_flf_aux2"]
theorem schemeO1BaseChange_flf_aux2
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
    (Scheme.Modules.pullbackComp π' g).hom.app (dualQuasicoherent E).obj ≫
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app (dualQuasicoherent E).obj ≫
      (Scheme.Modules.pullbackComp f π).inv.app (dualQuasicoherent E).obj ≫
      (Scheme.Modules.pullback f).map
        (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E)) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 (dualQuasicoherent E))).symm ≫
      φ.hom.hom =
    (Scheme.Modules.pullback π').map e.hom ≫
      schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E') := by
  intro D D' e f π π' hsq O1 O1' φ quot quot' eFLF h3 φFLF β
  have hφ := (schemeTautologicalO1_quasicoherentBaseChange_exists g D D' e).choose_spec.1
  have hφ' : (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
        φ.hom.hom =
      (Scheme.Modules.pullback π').map e.hom ≫
        schemeQuasicoherentDegreeOneQuotient D' := hφ
  exact hφ'


end HodgeAtoms.Stack

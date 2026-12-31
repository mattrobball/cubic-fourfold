module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_quotient
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclDualEqAux

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The tautological line of `P(E^∨)` pulled back along a section, with its inclusion in `E`. -/
noncomputable def schemeTautologicalInclAtSection {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T) :
    ((FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E)))).obj ⟶ E.obj :=
  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
    (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
    (Scheme.Modules.pullbackComp s
      (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).hom.app E.obj ≫
    (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
    (Scheme.Modules.pullbackId T).hom.app E.obj

/-- The inclusion of the tautological line at a section, followed by a morphism. -/
theorem schemeTautologicalInclAtSection_comp {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T)
    {G : T.Modules} (g : E.obj ⟶ G) :
    schemeTautologicalInclAtSection E s hs ≫ g =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
        (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp s
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj ≫ g := by
  simp only [schemeTautologicalInclAtSection, Category.assoc]

/-- The inclusion of the tautological line at a section is dual to the degree-one quotient at
that section. -/
theorem schemeTautologicalInclAtSection_eq_dual {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T) :
    ∃ (q : E.dual ⟶ (FiniteLocallyFreeSheaf.pullback s).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E))))
      (a : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≅
        ((FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).dual),
      q.hom = quotientAtSection (schemeDegreeOneQuotient E) s hs ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).symm ∧
      schemeTautologicalInclAtSection E s hs =
        (a.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := op ((FiniteLocallyFreeSheaf.pullback s).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalO1 (dualQuasicoherent E))))) (Y := op E.dual) q.op ≫
          (FiniteLocallyFreeSheaf.evalIso E).inv).hom := by
  let π := Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj
  let O := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E))
  let L := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E))
  have h₁ : L = O.dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj _
  let i : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E :=
    ObjectProperty.homMk (schemeTautologicalIncl E ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm)
  let Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
      schemeDegreeOneQuotient E)
  have hi : i.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) =
      schemeTautologicalIncl E := by
    simp [i]
  have hd := schemeTautologicalIncl_dual_eq_aux E h₁ i hi Q rfl
  have hsec := section_incl_eq_dual hs E i Q (eqToIso h₁) hd
  refine ⟨(finiteLocallyFreeSectionIso hs E.dual).inv ≫
    (FiniteLocallyFreeSheaf.pullback s).map Q,
    (FiniteLocallyFreeSheaf.pullback s).mapIso (eqToIso h₁) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso s O, ?_, ?_⟩
  rotate_left
  · refine Eq.trans ?_ (congrArg (fun m => m.hom) hsec)
    rw [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
      finiteLocallyFreeSectionIso_hom_hom, Scheme.Modules.pullbackCompIsoId_hom_app,
      schemeTautologicalInclAtSection]
    simp [i, π, eqToHom_map]
  · have hinv : (finiteLocallyFreeSectionIso hs E.dual).inv.hom =
        (Scheme.Modules.pullbackCompIsoId hs).inv.app E.dual.obj ≫
          eqToHom (finiteLocallyFree_pullback_pullback_obj s π E.dual).symm := by
      have h1 := congrArg (fun m => m.hom) (finiteLocallyFreeSectionIso hs E.dual).inv_hom_id
      rw [ObjectProperty.FullSubcategory.comp_hom, finiteLocallyFreeSectionIso_hom_hom] at h1
      rw [← cancel_mono (eqToHom (finiteLocallyFree_pullback_pullback_obj s π E.dual) ≫
        (Scheme.Modules.pullbackCompIsoId hs).hom.app E.dual.obj)]
      refine h1.trans ?_
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_app]
      rfl
    rw [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom, hinv,
      quotientAtSection_def]
    simp [Q, π, eqToHom_map]

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The named construction of `schemeTautologicalLineBaseChange`, for clients that
need its defining composite without unfolding the isomorphism across this module. -/
theorem schemeTautologicalLineBaseChange_def {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    schemeTautologicalLineBaseChange g D D' e =
      let f := @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
      let O1D : FiniteLocallyFreeSheaf _ :=
        (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
      let O1D' : FiniteLocallyFreeSheaf _ :=
        (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
      have h1 : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine D) = O1D.dual := by
        apply ObjectProperty.FullSubcategory.ext
        exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D)
      have h2 : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine D') = O1D'.dual := by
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
            (schemeTautologicalO1BaseChange g D D' e)).op)).symm ≪≫
        (eqToIso h2).symm := by
  rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
The dual of the scheme tautological inclusion, under the canonical pullback-dual and
double-dual identifications.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {T : Scheme.{u}}

/-- Explicit FLF duality identity characterizing `schemeTautologicalIncl E` in terms of
`schemeDegreeOneQuotient E`, with the canonical source and codomain isomorphisms. -/
theorem schemeTautologicalIncl_dual (E : FiniteLocallyFreeSheaf T) :
    let π := @Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
      (dualQuasicoherent E).property
    let O1 := (InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalO1 (dualQuasicoherent E))
    let L := (InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E))
    let src : L ≅ FiniteLocallyFreeSheaf.dual O1 :=
      ObjectProperty.isoMk _
        (eqToIso (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))))
    let cod : FiniteLocallyFreeSheaf.dual L ≅ O1 :=
      (FiniteLocallyFreeSheaf.dualIsoOfIso src).symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso O1).symm
    let inclf : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E :=
      ObjectProperty.homMk (schemeTautologicalIncl E ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm)
    (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ cod.hom =
      ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
        schemeDegreeOneQuotient E) := by
  intro π O1 L src cod inclf
  have hincl : inclf = schemeTautologicalInclFLF E := by
    apply ObjectProperty.hom_ext
    have h := schemeTautologicalInclFLF_hom E
    change schemeTautologicalIncl E ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm =
      (schemeTautologicalInclFLF E).hom
    rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hincl]
  exact schemeTautologicalInclFLF_dual E

end HodgeAtoms.Stack

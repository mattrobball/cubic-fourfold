module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison.degree_correction
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf QuasicoherentSheaf)

namespace HodgeAtoms

universe u

local notation "pback" => Scheme.Modules.pullback

/-- Serre side of the exceptional bundle normalization: for `g : T' ⟶ T`, a quasi-coherent
`D` on `T`, a finite locally free `E` on `T'` and an isomorphism `α : g^* D ≅ E^∨`, there is an
isomorphism `κ` from the pullback of `O(1)` along the projective-bundle map of `α` to `O(1)` on
`P(E^∨)`, such that pulling back `α⁻¹`, moving through the cartesian square and the degree-one
quotient of `D`, then `κ`, gives the degree-one quotient of `E`. -/
theorem exceptionalBundleNormalizationSerre {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (Eflf : FiniteLocallyFreeSheaf T')
    (α : (pback g).obj D.obj ≅ (Stack.dualQuasicoherent Eflf).obj) :
    ∃ κ : (pback (@Scheme.Modules.projectiveBundleMap T T' g D.obj
          (Stack.dualQuasicoherent Eflf).obj D.property (Stack.dualQuasicoherent Eflf).property
          α.hom (@IsIso.epi_of_iso _ _ _ _ α.hom (Iso.isIso_hom α)))).obj
          (Stack.schemeTautologicalO1 D).obj ≅
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent Eflf)).obj,
      (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent Eflf).obj : T'.Modules))).map α.inv ≫
        (pullbackComp (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent Eflf).obj : T'.Modules)) g).hom.app D.obj ≫
        (pullbackCongr (Stack.projectiveBundleMap_ofIso_isPullback g D.obj
          (Stack.dualQuasicoherent Eflf).obj α).w.symm).hom.app D.obj ≫
        (pullbackComp (@Scheme.Modules.projectiveBundleMap T T' g D.obj
          (Stack.dualQuasicoherent Eflf).obj D.property (Stack.dualQuasicoherent Eflf).property
          α.hom (@IsIso.epi_of_iso _ _ _ _ α.hom (Iso.isIso_hom α)))
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))).inv.app D.obj ≫
        (pback (@Scheme.Modules.projectiveBundleMap T T' g D.obj
          (Stack.dualQuasicoherent Eflf).obj D.property (Stack.dualQuasicoherent Eflf).property
          α.hom (@IsIso.epi_of_iso _ _ _ _ α.hom (Iso.isIso_hom α)))).map
          (Stack.schemeQuasicoherentDegreeOneQuotient D) ≫ κ.hom =
      Stack.schemeDegreeOneQuotient Eflf := by
  obtain ⟨κinv, hκspec, -⟩ :=
    Stack.schemeTautologicalO1_quasicoherentBaseChange_exists g D (Stack.dualQuasicoherent Eflf) α
  obtain ⟨c, hc⟩ := Stack.schemeQuasicoherentDegreeOneQuotient_correction Eflf
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ (Stack.schemeTautologicalO1 D)).symm ≪≫
    (ObjectProperty.ι _).mapIso κinv ≪≫ c, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map,
    reassoc_of% hκspec]
  exact (Iso.inv_hom_id_map_assoc α _ _).trans hc

end HodgeAtoms

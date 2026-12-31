module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The two degree-one quotients on the projective bundle of the dual of a finite locally
free sheaf differ by an automorphism of the tautological line. -/
theorem schemeQuasicoherentDegreeOneQuotient_correction {T : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T) :
    ∃ c : (schemeTautologicalO1 (dualQuasicoherent E)).obj ≅
        (schemeTautologicalO1 (dualQuasicoherent E)).obj,
      schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E) ≫ c.hom =
        schemeDegreeOneQuotient E := by
  obtain ⟨i, hi⟩ := schemeQuasicoherentDegreeOneQuotient_comparison (dualQuasicoherent E)
  have key : ∀ {A B C Dd : Scheme.Modules
        (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))}
      (X : A ⟶ C) (j : B ≅ C) (e : C ⟶ Dd),
      (X ≫ j.inv) ≫ (j.hom ≫ e) = X ≫ e := by
    intro A B C Dd X j e
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨i ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj
    (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom
    ⟨((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.relativeProjTwistingSheaf 1,
      ((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.isInvertible_relativeProjTwistingSheaf
        (gradedSymmetricAlgebra_isGeneratedInDegreeOne (dualQuasicoherent E)) 1⟩).symm, ?_⟩
  rw [hi, schemeDegreeOneQuotient_def]
  simp only [Iso.trans_hom]
  exact key
    ((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent E)).symm).hom.app
          (dualQuasicoherent E).obj ≫
      (Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom
        ((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.relativeProjToBase).inv.app
          (dualQuasicoherent E).obj ≫
      (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom).map
        (relProjDegreeOneQuotient (dualQuasicoherent E)))
    i
    (eqToHom (InvertibleSheaf.pullback_obj_obj
      (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom
      ⟨((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.relativeProjTwistingSheaf 1,
        ((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.isInvertible_relativeProjTwistingSheaf
          (gradedSymmetricAlgebra_isGeneratedInDegreeOne (dualQuasicoherent E)) 1⟩).symm)

end HodgeAtoms.Stack

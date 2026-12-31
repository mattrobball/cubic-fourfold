module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The first three factors of the universal degree-one quotient, applied to a pulled-back
section, give the pullback along the chart isomorphism of the degree-one twisting section
attached to that section. -/
@[blueprint "scheme_degree_one_quotient_chart_section"]
theorem schemeQuasicoherentDegreeOneQuotient_chart_section {T : Scheme.{u}}
    (D : QuasicoherentSheaf T) (U : T.affineOpens) (m : Γ(D.obj, U.1)) :
    ((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
        (relProjDegreeOneQuotient D)).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj).app
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
          (((Scheme.Modules.pullbackCongr
              (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj).app
            (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
            ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections
              D.obj U.1 m))) =
      (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
          (projectiveBundleIsoRelativeProj_toBase D)).symm)
        ((((gradedSymmetricAlgebra T).obj D).obj.relativeProjToTwistingSheaf
            Nat.cast_one).app U.1
          ((gradedSymmetricAlgebraXOneIso D).inv.app U.1 m)) := by
  haveI := D.property
  have h1 : ((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections
          D.obj U.1 m) =
      ((projectiveBundleIsoRelativeProj D).hom ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).pullbackSectionsLE D.obj U.1
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
          (projectiveBundleIsoRelativeProj_toBase D)).symm) m := by
    erw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _
      (projectiveBundleIsoRelativeProj_toBase D).symm m
  have h2 : ((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (((projectiveBundleIsoRelativeProj D).hom ≫
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).pullbackSectionsLE
          D.obj U.1
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
            (projectiveBundleIsoRelativeProj_toBase D)).symm) m) =
      (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
        ((Scheme.Modules.pullback
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).obj D.obj)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
          (projectiveBundleIsoRelativeProj_toBase D)).symm)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE
          D.obj U.1
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1) le_rfl m) :=
    Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ _ le_rfl
      (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
        (projectiveBundleIsoRelativeProj_toBase D)).symm) m
  have h3 : ((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
        (relProjDegreeOneQuotient D)).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        ((projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
          ((Scheme.Modules.pullback
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).obj D.obj)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
            (projectiveBundleIsoRelativeProj_toBase D)).symm)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE
            D.obj U.1
            (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1) le_rfl m)) =
      (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1)
          (projectiveBundleIsoRelativeProj_toBase D)).symm)
        ((relProjDegreeOneQuotient D).app
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE
            D.obj U.1
            (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1) le_rfl m)) :=
    Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  have h3b : (relProjDegreeOneQuotient D).app
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE
          D.obj U.1
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U.1) le_rfl m) =
      (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToTwistingSheaf
        Nat.cast_one).app U.1
        ((gradedSymmetricAlgebraXOneIso D).inv.app U.1 m) := by
    erw [Scheme.Hom.pullbackSectionsLE_self, relProjDegreeOneQuotient_def]
    exact TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient_app_pullbackSections
      T D.obj U.1 m
  rw [h1, h2, h3, h3b]

end HodgeAtoms.Stack

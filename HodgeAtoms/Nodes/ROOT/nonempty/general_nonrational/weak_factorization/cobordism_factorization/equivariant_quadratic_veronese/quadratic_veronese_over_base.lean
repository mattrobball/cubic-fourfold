module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The relative Proj comparison maps defining the quadratic Veronese map
commute with the projection to the base. -/
@[blueprint "quadratic_veronese_over_base"]
theorem quadraticVeroneseMap_overBase {X : Scheme} (D : QuasicoherentSheaf X) :
    let E₂ : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj D.obj
    quadraticVeroneseMap D ≫ E₂.projectiveBundleπ = Scheme.Modules.projectiveBundleπ D.obj := by
  let D₂ : QuasicoherentSheaf X :=
    ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
  let A := (gradedSymmetricAlgebra X).obj D
  let B := (gradedSymmetricAlgebra X).obj D₂
  let V := veroneseGradedAlgebra A 2
  let φ : B.obj ⟶ V.obj := (quadraticVeroneseAlgebraHom D).hom
  have hφ : ∀ (U : X.Opens), IsAffineOpen U →
      HomogeneousIdeal.irrelevant (V.obj.gradedSectionsGrading U) ≤
        HomogeneousIdeal.map (CommMon.gradedSectionsGradedHom φ U)
          (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)) := fun U hU ↦
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      have := quadraticVeroneseAlgebraHom_epi D i hi
      CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi φ U hU i
  have h1 : (Stack.projectiveBundleIsoRelativeProj D).hom ≫ A.obj.relativeProjToBase =
      Scheme.Modules.projectiveBundleπ D.obj :=
    Stack.projectiveBundleIsoRelativeProj_toBase D
  have h2 : ((Over.forget X).mapIso (relativeProjVeroneseIso A 2)).inv ≫
        V.obj.relativeProjToBase =
      A.obj.relativeProjToBase :=
    (relativeProjVeroneseIso A 2).inv.w
  have h3 : CommMon.relativeProjMap φ hφ ≫ B.obj.relativeProjToBase =
      V.obj.relativeProjToBase :=
    CommMon.relativeProjMap_relativeProjToBase φ hφ
  have h4 : (Stack.projectiveBundleIsoRelativeProj D₂).inv ≫
        Scheme.Modules.projectiveBundleπ D₂.obj =
      B.obj.relativeProjToBase := by
    have h := Stack.projectiveBundleIsoRelativeProj_toBase D₂
    calc (Stack.projectiveBundleIsoRelativeProj D₂).inv ≫
          Scheme.Modules.projectiveBundleπ D₂.obj
        = (Stack.projectiveBundleIsoRelativeProj D₂).inv ≫
            ((Stack.projectiveBundleIsoRelativeProj D₂).hom ≫ B.obj.relativeProjToBase) :=
          congrArg ((Stack.projectiveBundleIsoRelativeProj D₂).inv ≫ ·) h.symm
      _ = B.obj.relativeProjToBase := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  calc quadraticVeroneseMap D ≫ Scheme.Modules.projectiveBundleπ D₂.obj
      = (Stack.projectiveBundleIsoRelativeProj D).hom ≫
          ((Over.forget X).mapIso (relativeProjVeroneseIso A 2)).inv ≫
          CommMon.relativeProjMap φ hφ ≫
          (Stack.projectiveBundleIsoRelativeProj D₂).inv ≫
          Scheme.Modules.projectiveBundleπ D₂.obj :=
        congrArg (· ≫ Scheme.Modules.projectiveBundleπ D₂.obj) (quadraticVeroneseMap_def D)
    _ = (Stack.projectiveBundleIsoRelativeProj D).hom ≫
          ((Over.forget X).mapIso (relativeProjVeroneseIso A 2)).inv ≫
          CommMon.relativeProjMap φ hφ ≫ B.obj.relativeProjToBase := by
        rw [h4]
    _ = (Stack.projectiveBundleIsoRelativeProj D).hom ≫
          ((Over.forget X).mapIso (relativeProjVeroneseIso A 2)).inv ≫
          V.obj.relativeProjToBase := by
        rw [h3]
    _ = (Stack.projectiveBundleIsoRelativeProj D).hom ≫ A.obj.relativeProjToBase := by
        rw [h2]
    _ = Scheme.Modules.projectiveBundleπ D.obj := h1

end HodgeAtoms

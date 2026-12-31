module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map

public section

open AlgebraicGeometry CategoryTheory DirectSum TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The quadratic Veronese map is the composite of the projective-bundle to
relative-`Proj` isomorphism, the inverse relative Veronese isomorphism, the
relative `Proj` map of the canonical graded algebra map, and the inverse
projective-bundle isomorphism. -/
theorem quadraticVeroneseMap_def {X : Scheme} (D : QuasicoherentSheaf X) :
    quadraticVeroneseMap D =
      let D₂ : QuasicoherentSheaf X :=
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
      let A := (gradedSymmetricAlgebra X).obj D
      let B := (gradedSymmetricAlgebra X).obj D₂
      let V := veroneseGradedAlgebra A 2
      let φ : B.obj ⟶ V.obj := (quadraticVeroneseAlgebraHom D).hom
      (Stack.projectiveBundleIsoRelativeProj D).hom ≫
        ((Over.forget X).mapIso (relativeProjVeroneseIso A 2)).inv ≫
        CommMon.relativeProjMap φ (fun U hU ↦
          HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
            have := quadraticVeroneseAlgebraHom_epi D i hi
            CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi φ U hU i) ≫
        (Stack.projectiveBundleIsoRelativeProj D₂).inv := by
  rfl

end HodgeAtoms

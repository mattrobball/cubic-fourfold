module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.CommRingCat

public section

open AlgebraicGeometry CategoryTheory DirectSum TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The canonical map of projective bundles induced by the graded algebra
map to the even-degree Veronese algebra. -/
@[blueprint "quadratic_veronese_map"]
noncomputable def quadraticVeroneseMap {X : Scheme} (D : QuasicoherentSheaf X) :
    Scheme.Modules.projectiveBundle D.obj ⟶
      Scheme.Modules.projectiveBundle ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) :=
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
    (Stack.projectiveBundleIsoRelativeProj D₂).inv

/-- The canonical quadratic Veronese map of projective bundles is a closed immersion. -/
theorem quadraticVeroneseMap_isClosedImmersion {X : Scheme} (D : QuasicoherentSheaf X) :
    IsClosedImmersion (quadraticVeroneseMap D) := by
  unfold quadraticVeroneseMap
  dsimp only
  have := CommMon.isClosedImmersion_relativeProjMap_of_epi
    (quadraticVeroneseAlgebraHom D).hom (quadraticVeroneseAlgebraHom_epi D)
  infer_instance

end HodgeAtoms

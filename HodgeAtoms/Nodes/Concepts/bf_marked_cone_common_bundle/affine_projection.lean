module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_scheme

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On an affine chart, projectivity of the target sections splits the projection. -/
theorem flat_pure_totalSpaceMap_of_epi_spec {R : CommRingCat.{u}}
    {N M : FiniteLocallyFreeSheaf (Spec R)} (φ : N ⟶ M) [Epi φ.hom]
    (d : ℕ) (hrank : ∀ a : Spec R, N.rank a = M.rank a + d) :
    Flat ((totalSpaceScheme (Spec R)).map φ).left ∧
      PureRelativeDimension d ((totalSpaceScheme (Spec R)).map φ).left := by
  let F := FiniteLocallyFreeSheaf.toQuasicoherent (Spec R) ⋙ (tildeEquiv (R := R)).inverse
  haveI : Epi (F.map φ) := (ModuleCat.epi_iff_surjective _).mpr
    (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent φ.hom)
  haveI : Module.Projective R (F.obj M) := M.finite_projective_moduleSpecΓ.2
  let s := Projective.factorThru (𝟙 (F.obj M)) (F.map φ)
  have hs : F.preimage s ≫ φ = 𝟙 M := by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, F.map_id]
    exact Projective.factorThru_comp _ _
  exact locallySplit_totalSpaceMap_scheme N M φ (F.preimage s) hs d hrank

end HodgeAtoms.Stack

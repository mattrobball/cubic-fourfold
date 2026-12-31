module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
import TauCeti.AlgebraicGeometry.Cone.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.DegreeOne

/-!
# The map of the normal cone induced by a conormal surjection is a closed immersion
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The morphism from the normal cone to the total space of `E` induced by a surjection
`q : E^∨ ⟶ I/I²` is a closed immersion. -/
@[blueprint "normal_cone_map_closed"]
theorem isClosedImmersion_normalConeToTotalSpace_left {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U)
    (q : E.dual.obj ⟶ i.conormal.obj) [Epi q] :
    AlgebraicGeometry.IsClosedImmersion (normalConeToTotalSpace i E q).left := by
  let q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
    ObjectProperty.homMk q
  let C := Over.mk i.normalConeToBase
  let ε := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
  let σ := (MorphismProperty.Over.forget _ _ U).map
    ((relativeSpec U).map ((symmetricAlgebra U).map q').op)
  have h : normalConeToTotalSpace i E q = ε ≫ σ := by
    apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).injective
    have h₁ := normalConeToTotalSpace_linearForm i E q (S := C) (𝟙 C)
    refine (congrArg _ (Category.id_comp _).symm).trans (h₁.trans ?_)
    refine Eq.trans (congrArg (fun m => (Scheme.Modules.pullback C.hom).map q ≫
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C m) (Category.id_comp ε)) ?_
    exact (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map q' C ε).symm
  have hε : AlgebraicGeometry.IsClosedImmersion ε.left := by
    change AlgebraicGeometry.IsClosedImmersion i.normalConeToNormalSheafOver.left
    rw [Scheme.Hom.normalConeToNormalSheafOver_left]
    exact Scheme.Hom.isClosedImmersion_normalConeToNormalSheaf i
  have hσ : AlgebraicGeometry.IsClosedImmersion σ.left := by
    let g := (gradedSymmetricAlgebra U).map q'
    have h₁ : Epi (g.hom.hom.hom 1) :=
      @QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one U
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) i.conormal q ‹Epi q›
    have hg : ∀ n, 0 < n → Epi (g.hom.hom.hom n) := fun n hn =>
      CommMon.epi_hom_hom_of_epi_one g.hom
        (isGeneratedInDegreeOne_gradedSymmetricAlgebra i.conormal) n hn
    exact GradedQuasicoherentAlgebra.isClosedImmersion_relativeSpec_map_toQuasicoherentAlgebra_map
      g hg
  rw [h]
  change AlgebraicGeometry.IsClosedImmersion (ε.left ≫ σ.left)
  exact @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ ε.left σ.left hε hσ

end HodgeAtoms.Stack

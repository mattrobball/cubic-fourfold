module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Compatible maps to an algebraic space descend along a jointly surjective étale family of
schemes. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_etale_descent.local_maps_glue"]
theorem wellNighAffineCoarseAmongSpacesEtaleDescentLocalMapsGlue
    (U : Scheme.{u}) (A : AlgSpace.{u}) (I : Type u) (B : I → Scheme.{u})
    (e : ∀ i, B i ⟶ U)
    (d : ∀ i, AlgSpace.ofScheme.obj (B i) ⟶ A)
    (hCover : Presieve.ofArrows B e ∈ AlgebraicGeometry.Scheme.etalePrecoverage U)
    (hOverlap : Presieve.Arrows.Compatible A.obj e (fun i => AlgSpace.homFromSchemeEquiv (B i) A (d i))) :
    ∃ d₀ : AlgSpace.ofScheme.obj U ⟶ A,
      hOverlap.familyOfElements.IsAmalgamation (AlgSpace.homFromSchemeEquiv U A d₀) := by
  classical
  have hIsSheaf : Presheaf.IsSheaf Scheme.fppfTopology A.obj := A.property.isSheaf
  have hIsSheaf' : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A.obj).1 hIsSheaf
  have hFppf : Presieve.ofArrows B e ∈ Scheme.fppfPrecoverage U := by
    have hc : Presieve.ofArrows B e ∈ Scheme.precoverage @Etale U := by
      simpa [Scheme.etalePrecoverage] using hCover
    have h1 := (Scheme.ofArrows_mem_precoverage_iff @Etale).1 hc
    have h2 : (∀ (x : ↥U), ∃ i, x ∈ Set.range ⇑(e i)) ∧
        ∀ i, (@Flat ⊓ @LocallyOfFinitePresentation) (e i) :=
      ⟨h1.1, fun i ↦ ⟨((Etale.iff_flat_and_formallyUnramified).1 (h1.2 i)).1,
        (((Etale.iff_flat_and_formallyUnramified).1 (h1.2 i)).2.2)⟩⟩
    have h3 := (Scheme.ofArrows_mem_precoverage_iff
      (@Flat ⊓ @LocallyOfFinitePresentation)).mpr h2
    simpa [Scheme.fppfPrecoverage] using h3
  have hSheaf : Presieve.IsSheafFor A.obj (Presieve.ofArrows B e) :=
    hIsSheaf'.isSheafFor_of_mem_precoverage hFppf
  refine ⟨(AlgSpace.homFromSchemeEquiv U A).symm
    (hSheaf.amalgamate hOverlap.familyOfElements hOverlap.familyOfElements_compatible), ?_⟩
  have ht : AlgSpace.homFromSchemeEquiv U A ((AlgSpace.homFromSchemeEquiv U A).symm
      (hSheaf.amalgamate hOverlap.familyOfElements hOverlap.familyOfElements_compatible)) =
      hSheaf.amalgamate hOverlap.familyOfElements hOverlap.familyOfElements_compatible :=
    Equiv.apply_symm_apply _ _
  rw [ht]
  exact hSheaf.isAmalgamation hOverlap.familyOfElements_compatible

end HodgeAtoms.Stack

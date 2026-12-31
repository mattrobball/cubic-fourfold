module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FinitePresentationGlueingAlongMono
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- A morphism is étale if every source point lifts to a chart smooth of the
same relative dimension over both the source and the target. -/
@[blueprint "HodgeAtoms.Stack.insertion_smooth"]
theorem insertion_smooth {Y S : Scheme.{u}} (f : Y ⟶ S)
    (h : ∀ y : Y, ∃ (X : Scheme.{u}) (g : X ⟶ Y) (m : ℕ),
      y ∈ Set.range g ∧ SmoothOfRelativeDimension m g ∧
      SmoothOfRelativeDimension m (g ≫ f)) : Etale f := by
  apply (Etale.iff_smoothOfRelativeDimension_zero f).mpr
  apply IsZariskiLocalAtSource.of_forall_exists_ι_comp (P := @SmoothOfRelativeDimension 0)
  intro y
  obtain ⟨X,g,m,hy,hg,hgf⟩ := h y
  have : Smooth g := SmoothOfRelativeDimension.smooth m g
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  let U : Y.Opens := ⟨Set.range g, g.isOpenMap.isOpen_range⟩
  refine ⟨U, hy, ?_⟩
  have hi : Set.range g ⊆ Set.range U.ι := fun z hz => ⟨⟨z, hz⟩, rfl⟩
  let j := IsOpenImmersion.lift U.ι g hi
  have hj : j ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  have : Surjective j := by
    constructor
    intro z
    obtain ⟨x,hx⟩ := (show (U.ι z) ∈ Set.range g from z.2)
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hj, hx]
  have : SmoothOfRelativeDimension m j :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension m)
      (Stacks.CategoryTheory.Over.isPullback_id_of_mono hj) hg
  have : Smooth j := SmoothOfRelativeDimension.smooth m j
  have : SmoothOfRelativeDimension m (j ≫ U.ι ≫ f) := by
    rw [← Category.assoc, hj]
    exact hgf
  have : Smooth (j ≫ U.ι ≫ f) := SmoothOfRelativeDimension.smooth m _
  have : LocallyOfFinitePresentation (U.ι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective j _
  exact SmoothOfRelativeDimension.of_comp_surjective (m := m) (n := 0) j (U.ι ≫ f)

end HodgeAtoms.Stack

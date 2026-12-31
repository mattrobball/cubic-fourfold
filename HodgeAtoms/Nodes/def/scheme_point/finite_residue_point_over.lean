module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.AlgebraicGeometry.ResidueDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Over every point in the image of a quasi-compact morphism locally of finite type there is a
point with finite residue field extension. -/
@[blueprint "exists_finite_residue_point_over"]
theorem exists_apply_eq_residueDegree_ne_zero {X Y : Scheme.{u}} (g : X ⟶ Y)
    [LocallyOfFiniteType g] [QuasiCompact g] (x₀ : X) :
    ∃ x : X, g x = g x₀ ∧ g.residueDegree x ≠ 0 := by
  have : Nonempty (g.fiber (g x₀)) := ⟨g.asFiber x₀⟩
  have : CompactSpace (g.fiber (g x₀)) :=
    QuasiCompact.compactSpace_of_compactSpace (g.fiberToSpecResidueField (g x₀))
  obtain ⟨w, -, hw⟩ := (isClosed_univ (X := g.fiber (g x₀))).exists_closed_singleton
    Set.univ_nonempty
  have hclosed : IsClosed ({g.fiberHomeo (g x₀) w} : Set (g ⁻¹' {g x₀})) := by
    have h := (g.fiberHomeo (g x₀)).isClosedMap _ hw
    rwa [Set.image_singleton] at h
  have key : ∀ (y : Y) (x : X) (hx : g x = y),
      IsClosed ({⟨x, hx⟩} : Set (g ⁻¹' {y})) → g.residueDegree x ≠ 0 := by
    intro y x hx h
    subst hx
    have h' : IsClosed ({g.asFiber x} : Set (g.fiber (g x))) := by
      have e : (g.fiberHomeo (g x)).symm ⟨x, rfl⟩ = g.asFiber x := by
        apply (g.fiberι (g x)).isEmbedding.injective
        rw [g.fiberι_asFiber]
        exact congrArg Subtype.val ((g.fiberHomeo (g x)).apply_symm_apply ⟨x, rfl⟩)
      have h'' := (g.fiberHomeo (g x)).symm.isClosedMap _ h
      rwa [Set.image_singleton, e] at h''
    exact (g.residueDegree_ne_zero_iff x).mpr
      ((Stacks.AlgebraicGeometry.isClosed_asFiber_iff_finite_residueField g x).1 h')
  exact ⟨(g.fiberHomeo (g x₀) w).1, (g.fiberHomeo (g x₀) w).2,
    key (g x₀) _ (g.fiberHomeo (g x₀) w).2 hclosed⟩

end HodgeAtoms

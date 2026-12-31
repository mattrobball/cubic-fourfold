module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.pure_rel_dim_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In a commutative square of schemes with a flat map followed by a smooth map on one side and a
smooth surjection on the other, the remaining map is flat of the expected pure relative
dimension. -/
theorem flat_pure_of_smooth_square {P Q U T : Scheme.{u}} (μ : P ⟶ Q) (κ : Q ⟶ T) (π : P ⟶ U)
    (σ : U ⟶ T) (h : μ ≫ κ = π ≫ σ) {d r s : ℕ} (hμ : Flat μ) (dμ : PureRelativeDimension d μ)
    (lμ : LocallyOfFiniteType μ) (hκ : SmoothOfRelativeDimension r κ) (sπ : Surjective π)
    (hπ : SmoothOfRelativeDimension s π) (lσ : LocallyOfFiniteType σ) :
    Flat σ ∧ PureRelativeDimension (d + r - s) σ ∧ (Nonempty U → s ≤ d + r) := by
  obtain ⟨hκs, hκd⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension κ).mp hκ
  obtain ⟨hπs, hπd⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension π).mp hπ
  have hflat : Flat (π ≫ σ) := h ▸ inferInstanceAs (Flat (μ ≫ κ))
  have hpure : PureRelativeDimension (d + r) (π ≫ σ) := by
    rw [← h, Nat.add_comm]
    exact pureRelativeDimension_comp_of_flat μ κ d r hμ lμ inferInstance dμ hκd
  refine ⟨Flat.of_comp_surjective π σ,
    pureRelativeDimension_of_flat_surjective_comp π σ s (d + r), fun ⟨x⟩ => ?_⟩
  obtain ⟨y, -⟩ := π.surjective x
  have : Nonempty P := ⟨y⟩
  exact le_of_pureRelativeDimension_flat_surjective_comp π σ s (d + r)

end HodgeAtoms.Stack

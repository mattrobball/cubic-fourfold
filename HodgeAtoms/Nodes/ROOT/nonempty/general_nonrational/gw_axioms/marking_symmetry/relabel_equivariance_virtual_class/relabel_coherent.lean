module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_components

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A square on the slice extends to the given absolute map by the comparison cells. -/
theorem relabelCellOfCoherentComparisons {S : Scheme.{0}}
    {M B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M)}
    {j : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} M i) (hj : IsSliceInclusion.{1, 0, 0, 1} B j)
    {p₀ : M ⟶ B} {p : sliceExtension M ⟶ sliceExtension B}
    (ip : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ j)
    {r₀ : M ⟶ M} {b₀ : B ⟶ B}
    {r : sliceExtension M ⟶ sliceExtension M} {b : sliceExtension B ⟶ sliceExtension B}
    (hr : IsCoherentSliceComparison rfl rfl r₀ r)
    (hb : IsCoherentSliceComparison rfl rfl b₀ b)
    (e : r₀ ≫ p₀ ≅ p₀ ≫ b₀) : Nonempty (r ≫ p ≅ p ≫ b) := by
  obtain ⟨u⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hi hi r₀ r hr
  obtain ⟨v⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hj hj b₀ b hb
  obtain ⟨E, _⟩ := relabelCellWithComponents hi ip u v e
  exact ⟨E⟩

end HodgeAtoms.Stack

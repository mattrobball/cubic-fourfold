module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.KrullDimension
public import StacksFrontier.Topology.Dimension.DimensionLEOne

public section

open TopologicalSpace

namespace HodgeAtoms

/-- In a Noetherian `T0` quasi-sober space of topological Krull dimension at most one,
two distinct irreducible components meet in a finite set of points.

Applied to a scheme of dimension at most one of finite type over a field (for example a curve),
this says that the irreducible components of the curve meet in finitely many points; it is the
finiteness hypothesis needed to express the degree of a line bundle on the curve as the sum of
its degrees on the irreducible components (`TauCeti.AlgebraicGeometry.LineBundleClass.
eulerDegree_eq_sum_intersectionNumber_vanishingIdeal`). -/
@[blueprint "irreducibleComponents_inter_finite"]
theorem irreducibleComponents_inter_finite {X : Type*} [TopologicalSpace X]
    [T0Space X] [NoetherianSpace X] [QuasiSober X]
    (hdim : topologicalKrullDim X ≤ 1) {Z W : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X) (hZW : Z ≠ W) :
    (Z ∩ W).Finite := by
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hWc : IsClosed W := isClosed_of_mem_irreducibleComponents W hW
  have hZi : IsIrreducible Z := hZ.1
  have hWi : IsIrreducible W := hW.1
  have : NoetherianSpace ↥Z :=
    Topology.IsInducing.noetherianSpace (Topology.IsInducing.subtypeVal (t := Z))
  have : QuasiSober ↥Z := Topology.IsClosedEmbedding.quasiSober hZc.isClosedEmbedding_subtypeVal
  have : IrreducibleSpace ↥Z := Subtype.irreducibleSpace hZi
  have hdimZ : topologicalKrullDim ↥Z ≤ 1 :=
    (topologicalKrullDim_subspace_le X Z).trans hdim
  let T : Set ↥Z := Subtype.val ⁻¹' W
  have hTc : IsClosed T := hWc.preimage continuous_subtypeVal
  have hne : T ≠ Set.univ := by
    intro hEq
    apply hZW
    have hsub : Z ⊆ W := by
      intro x hx
      have hxT : (⟨x, hx⟩ : ↥Z) ∈ T := by rw [hEq]; exact Set.mem_univ _
      exact hxT
    exact hZ.eq_of_subset hWi hsub
  have hfin := Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ (X := ↥Z) hdimZ hTc hne
  have himage : Subtype.val '' T = Z ∩ W := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hxZ, hxW⟩
      exact ⟨⟨x, hxZ⟩, hxW, rfl⟩
  rw [← himage]
  exact hfin.image Subtype.val

end HodgeAtoms

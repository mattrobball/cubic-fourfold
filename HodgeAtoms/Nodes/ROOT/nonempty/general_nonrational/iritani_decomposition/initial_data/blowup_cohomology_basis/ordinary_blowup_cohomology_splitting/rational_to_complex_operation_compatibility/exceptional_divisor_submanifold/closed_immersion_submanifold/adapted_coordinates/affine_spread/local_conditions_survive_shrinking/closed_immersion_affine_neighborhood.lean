module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Smooth.Adapted
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Maps.Basic
public import Hironaka.Scheme.Smooth.EtaleCoordinates

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- An affine neighborhood in the ambient scheme can be chosen inside a given
ambient neighborhood and with its inverse image inside any chosen neighborhood
of a point, for a morphism of schemes whose underlying map is inducing. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.closed_immersion_affine_neighborhood"]
theorem closed_immersion_affine_neighborhood
    (Y W : Scheme) (i : W ⟶ Y) (hi : Topology.IsInducing i)
    (w : W) (O : W.Opens) (hw : w ∈ O)
    (N : Y.Opens) (hN : i w ∈ N) :
    ∃ U : Y.affineOpens, i w ∈ U.1 ∧ U.1 ≤ N ∧ i ⁻¹ᵁ U.1 ≤ O := by
  classical
  obtain ⟨t, htopen, htpre⟩ := hi.isOpen_iff.mp O.isOpen
  let V : Y.Opens := N ⊓ ⟨t, htopen⟩
  have hiw : i w ∈ t := by
    have hw' : w ∈ i ⁻¹' t := by
      rw [htpre]
      exact hw
    exact hw'
  have hV : i w ∈ V := ⟨hN, hiw⟩
  obtain ⟨U, hUaff, hiwU, hUV⟩ := exists_isAffineOpen_mem_and_subset hV
  refine ⟨⟨U, hUaff⟩, hiwU, ?_, ?_⟩
  · intro y hy
    exact (hUV hy).1
  · intro w' hw'
    have hiw' : i w' ∈ t := (hUV hw').2
    have hw'' : w' ∈ i ⁻¹' t := hiw'
    rw [htpre] at hw''
    exact hw''

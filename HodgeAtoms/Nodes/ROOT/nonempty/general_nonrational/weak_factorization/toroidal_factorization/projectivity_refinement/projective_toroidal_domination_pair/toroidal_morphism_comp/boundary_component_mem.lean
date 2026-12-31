module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api

/-!
# Points of the complement lie on boundary components
-/

public section

open TopologicalSpace

namespace HodgeAtoms

/-- A point outside an open `U` lies on a boundary component. -/
@[blueprint "exists_mem_boundary_component"]
theorem exists_mem_boundary_component {T : Type} [TopologicalSpace T] {U : Set T} (hU : IsOpen U)
    {x : T} (hx : x ∉ U) :
    ∃ r : (toroidalBoundaryComplex T U).Ray, x ∈ toroidalBoundaryComplex.component r := by
  let x' : (Uᶜ : Set T) := ⟨x, hx⟩
  have hc : IsClosed (Uᶜ : Set T) := hU.isClosed_compl
  let E : IrreducibleCloseds T :=
    ⟨Subtype.val '' irreducibleComponent x',
      isIrreducible_irreducibleComponent.image _ continuous_subtypeVal.continuousOn,
      hc.isClosedMap_subtypeVal _ isClosed_irreducibleComponent⟩
  have hE : (E : Set T) ⊆ Uᶜ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hmax : Maximal (fun F : IrreducibleCloseds T => (F : Set T) ⊆ Uᶜ) E := by
    refine ⟨hE, fun F hF hEF => ?_⟩
    have hF' : IsIrreducible (Subtype.val ⁻¹' (F : Set T) : Set (Uᶜ : Set T)) := by
      have himg : Subtype.val '' (Subtype.val ⁻¹' (F : Set T) : Set (Uᶜ : Set T)) = F := by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
        exact Set.inter_eq_left.2 hF
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := F.isIrreducible.nonempty
        exact ⟨⟨y, hF hy⟩, hy⟩
      · intro u v hu hv h1 h2
        obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
        obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
        obtain ⟨y, hy, hyu⟩ := h1
        obtain ⟨z, hz, hzv⟩ := h2
        obtain ⟨w, hw, hwu, hwv⟩ := F.isIrreducible.isPreirreducible u' v' hu' hv'
          ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
        exact ⟨⟨w, hF hw⟩, hw, hwu, hwv⟩
    have hsub : irreducibleComponent x' ⊆ Subtype.val ⁻¹' (F : Set T) := fun y hy =>
      hEF ⟨y, hy, rfl⟩
    have h := (irreducibleComponent_mem_irreducibleComponents x').2 hF' hsub
    intro y hy
    exact ⟨⟨y, hF hy⟩, h hy, rfl⟩
  have h : E ∈ Set.range (toroidalBoundaryComplex.component (T := T) (U := U)) := by
    rw [toroidalBoundaryComplex.range_component]
    exact hmax
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [hr]
  exact ⟨x', mem_irreducibleComponent, rfl⟩

end HodgeAtoms

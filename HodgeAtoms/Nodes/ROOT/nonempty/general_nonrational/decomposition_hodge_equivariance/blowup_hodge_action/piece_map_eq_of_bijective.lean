module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.Dimension.DirectSum

public section

noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- A `ℚ`-linear equivalence whose complexification sends every Hodge piece into the matching
target piece maps those pieces onto the matching target pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.piece_map_eq_of_bijective"]
theorem rationalHodgePiece_map_eq_of_bijective
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W]
    [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (D : RationalHodgeStructure V) (E : RationalHodgeStructure W)
    (f : V ≃ₗ[ℚ] W)
    (hf : ∀ pq : ℤ × ℤ, (D.piece pq).map (f.toLinearMap.baseChange ℂ) ≤ E.piece pq) :
    ∀ pq : ℤ × ℤ, (D.piece pq).map (f.toLinearMap.baseChange ℂ) = E.piece pq := by
  intro pq
  let F : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W) := f.baseChange ℚ ℂ V W
  have hF : f.toLinearMap.baseChange ℂ = F.toLinearMap :=
    (LinearEquiv.coe_baseChange (R := ℚ) (A := ℂ) (M := V) (N := W) f).symm
  have himg_eq_range (ij : ℤ × ℤ) :
      (D.piece ij).map (f.toLinearMap.baseChange ℂ) =
        LinearMap.range (F.toLinearMap.comp (Submodule.subtype (D.piece ij))) := by
    rw [hF]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hinj (ij : ℤ × ℤ) :
      Function.Injective (F.toLinearMap.comp (Submodule.subtype (D.piece ij))) :=
    (LinearEquiv.injective F).comp (Submodule.injective_subtype _)
  have hrank_img (ij : ℤ × ℤ) :
      Module.finrank ℂ ((D.piece ij).map (f.toLinearMap.baseChange ℂ)) =
        Module.finrank ℂ (D.piece ij) := by
    rw [himg_eq_range, LinearMap.finrank_range_of_inj (hinj ij)]
  have hrank_le (ij : ℤ × ℤ) :
      Module.finrank ℂ (D.piece ij) ≤ Module.finrank ℂ (E.piece ij) := by
    rw [← hrank_img ij]
    exact Submodule.finrank_mono (hf ij)
  have : FiniteDimensional ℂ (ℂ ⊗[ℚ] V) := inferInstance
  have : FiniteDimensional ℂ (ℂ ⊗[ℚ] W) := inferInstance
  classical
  have hsumD :
      ∑ᶠ ij : ℤ × ℤ, Module.finrank ℂ (D.piece ij) = Module.finrank ℂ (ℂ ⊗[ℚ] V) :=
    TauCeti.finsum_finrank_eq_finrank_of_isInternal D.isInternal D.finite_support
  have hsumE :
      ∑ᶠ ij : ℤ × ℤ, Module.finrank ℂ (E.piece ij) = Module.finrank ℂ (ℂ ⊗[ℚ] W) :=
    TauCeti.finsum_finrank_eq_finrank_of_isInternal E.isInternal E.finite_support
  have hVW : Module.finrank ℂ (ℂ ⊗[ℚ] V) = Module.finrank ℂ (ℂ ⊗[ℚ] W) :=
    LinearEquiv.finrank_eq F
  -- Compare finite sums over the union of supports.
  let SD := D.finite_support.toFinset
  let SE := E.finite_support.toFinset
  let S : Finset (ℤ × ℤ) := SD ∪ SE
  have hsuppD : Function.support (fun ij => Module.finrank ℂ (D.piece ij)) ⊆ ↑SD := by
    intro ij hij
    have hne : D.piece ij ≠ ⊥ := fun hbot => hij (by simp [hbot])
    simpa [SD, Set.Finite.mem_toFinset] using hne
  have hsuppE : Function.support (fun ij => Module.finrank ℂ (E.piece ij)) ⊆ ↑SE := by
    intro ij hij
    have hne : E.piece ij ≠ ⊥ := fun hbot => hij (by simp [hbot])
    simpa [SE, Set.Finite.mem_toFinset] using hne
  have hsumD' : ∑ ij ∈ S, Module.finrank ℂ (D.piece ij) = Module.finrank ℂ (ℂ ⊗[ℚ] V) := by
    rw [← hsumD, finsum_eq_sum_of_support_subset _
      (hsuppD.trans (Finset.subset_union_left (s₁ := SD) (s₂ := SE)))]
  have hsumE' : ∑ ij ∈ S, Module.finrank ℂ (E.piece ij) = Module.finrank ℂ (ℂ ⊗[ℚ] W) := by
    rw [← hsumE, finsum_eq_sum_of_support_subset _
      (hsuppE.trans (Finset.subset_union_right (s₁ := SD) (s₂ := SE)))]
  have hEq_sum : ∑ ij ∈ S, Module.finrank ℂ (D.piece ij) =
      ∑ ij ∈ S, Module.finrank ℂ (E.piece ij) := by
    rw [hsumD', hsumE', hVW]
  have hrank_eq (ij : ℤ × ℤ) :
      Module.finrank ℂ (D.piece ij) = Module.finrank ℂ (E.piece ij) := by
    by_cases hS : ij ∈ S
    · exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hrank_le i)).1 hEq_sum ij hS
    · have hD : Module.finrank ℂ (D.piece ij) = 0 := by
        have : ij ∉ Function.support (fun k => Module.finrank ℂ (D.piece k)) :=
          fun h => hS (Finset.mem_union_left SE (hsuppD h))
        simpa [Function.mem_support] using this
      have hE : Module.finrank ℂ (E.piece ij) = 0 := by
        have : ij ∉ Function.support (fun k => Module.finrank ℂ (E.piece k)) :=
          fun h => hS (Finset.mem_union_right SD (hsuppE h))
        simpa [Function.mem_support] using this
      simp [hD, hE]
  refine Submodule.eq_of_le_of_finrank_eq (hf pq) ?_
  rw [hrank_img pq, hrank_eq pq]

end HodgeAtoms

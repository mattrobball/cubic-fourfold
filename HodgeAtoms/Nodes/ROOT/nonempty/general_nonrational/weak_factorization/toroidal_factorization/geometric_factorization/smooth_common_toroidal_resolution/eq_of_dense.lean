module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Two morphisms into the source of a separated morphism `π` that is an isomorphism over an open
`V` agree once their composites with `π` agree and the preimage of `V` is dense in a reduced
source. -/
@[blueprint "eq_of_comp_eq_of_dense_preimage"]
theorem eq_of_comp_eq_of_dense {T B Y : Scheme} (π : B ⟶ Y) [IsSeparated π]
    (V : Y.Opens) [IsIso (π ∣_ V)] [AlgebraicGeometry.IsReduced T] (f g : T ⟶ B) (h : f ≫ π = g ≫ π)
    (hd : Dense (((f ≫ π) ⁻¹ᵁ V : T.Opens) : Set T)) : f = g := by
  set O := (f ≫ π) ⁻¹ᵁ V
  have : IsDominant O.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated π h O.ι ?_
  have hf : Set.range (O.ι ≫ f).base ⊆ Set.range (π ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2
  have hg : Set.range (O.ι ≫ g).base ⊆ Set.range (π ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : (g ≫ π).base x.1 ∈ V := by rw [← h]; exact x.2
    exact hx
  rw [← IsOpenImmersion.lift_fac (π ⁻¹ᵁ V).ι _ hf, ← IsOpenImmersion.lift_fac (π ⁻¹ᵁ V).ι _ hg]
  congr 1
  have : Mono ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [← morphismRestrict_ι]
    infer_instance
  rw [← cancel_mono ((π ⁻¹ᵁ V).ι ≫ π), ← Category.assoc, ← Category.assoc,
    IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
  simp [h]

end HodgeAtoms

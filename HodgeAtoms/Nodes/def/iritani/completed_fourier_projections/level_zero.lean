module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps

public section

namespace HodgeAtoms

/-- Let `Φ` be an isomorphism from the completion of a filtered space to a space of families, and
suppose agreement modulo level `n` is agreement of the values at the indices near the cone. Then
the values of an element of level `n` at those indices are zero. -/
@[blueprint "completed_map_value_eq_zero_of_mem_level"]
theorem completedMap_value_eq_zero_of_mem_level {V Λ M P : Type}
    {iV : AddCommGroup V} {mV : Module ℂ V} {iP : AddCommMonoid P} {mP : Module ℂ P}
    {C : Submodule ℂ V} {lev : ℕ → Submodule ℂ C} (hlev : Antitone lev)
    {X : Submodule ℂ (Λ × ℤ → M → P)}
    (Φ : (TauCeti.ModuleTower.quotients (R := ℂ) (M := C) lev hlev).lim ≃ₗ[ℂ] X)
    {far : ℕ → Λ → Prop} {n : ℕ}
    (hnear : ∀ (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := C) lev hlev).lim) (v : C),
      TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := C) lev hlev n v =
          (TauCeti.ModuleTower.quotients (R := ℂ) (M := C) lev hlev).limπ n t ↔
        ∀ (l : Λ) (m : M), far n l → (Φ t).val (l, 0) m =
          (Φ (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := C) lev hlev v)).val (l, 0) m)
    {v : C} (hv : v ∈ lev n) (l : Λ) (m : M) (hl : far n l) :
    (Φ (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := C) lev hlev v)).val (l, 0) m = 0 := by
  have hv0 := (TauCeti.ModuleTower.quotientsπ_eq_zero_iff _ hlev (n := n) (x := v)).mpr hv
  have h1 := (hnear (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := C) lev hlev v) 0).mp (by
    rw [map_zero, ← LinearMap.comp_apply, TauCeti.ModuleTower.limπ_comp_toLimQuotients]
    exact hv0.symm) l m hl
  refine h1.trans ?_
  rw [map_zero, map_zero]
  rfl

end HodgeAtoms

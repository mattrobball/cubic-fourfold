module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

public section

namespace HodgeAtoms

/-- A relation between two modules which is closed under addition and scalars and is
single-valued defines a linear map on the span of any set of elements it relates to something. The
values lie in every submodule containing all related values. -/
@[blueprint "exists_linear_map_of_relation"]
theorem exists_linearMap_of_relation {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (Rel : V → W → Prop)
    (hadd : ∀ {v v' w w'}, Rel v w → Rel v' w' → Rel (v + v') (w + w'))
    (hsmul : ∀ (c : k) {v w}, Rel v w → Rel (c • v) (c • w))
    (huniq : ∀ {v w w'}, Rel v w → Rel v w' → w = w')
    (s : Set V) (hs : ∀ v ∈ s, ∃ w, Rel v w) :
    ∃ φ : Submodule.span k s →ₗ[k] W, (∀ (v : Submodule.span k s) (w : W), Rel v.val w → φ v = w) ∧
      ∀ N : Submodule k W, (∀ v w, Rel v w → w ∈ N) → ∀ v, φ v ∈ N := by
  classical
  by_cases hne : ∃ v w, Rel v w
  · obtain ⟨v₀, w₀, h₀⟩ := hne
    have hzero : Rel 0 0 := by
      have h := hsmul 0 h₀
      rwa [zero_smul, zero_smul] at h
    let E : Submodule k V :=
      { carrier := {v | ∃ w, Rel v w}
        add_mem' := fun ⟨w, h⟩ ⟨w', h'⟩ => ⟨w + w', hadd h h'⟩
        zero_mem' := ⟨0, hzero⟩
        smul_mem' := fun c _ ⟨w, h⟩ => ⟨c • w, hsmul c h⟩ }
    have hE : Submodule.span k s ≤ E := Submodule.span_le.mpr hs
    let ψ : E →ₗ[k] W :=
      { toFun := fun v => v.property.choose
        map_add' := fun v v' => huniq (v + v').property.choose_spec
          (hadd v.property.choose_spec v'.property.choose_spec)
        map_smul' := fun c v => huniq (c • v).property.choose_spec
          (hsmul c v.property.choose_spec) }
    have hψ (v : E) : Rel v.val (ψ v) := v.property.choose_spec
    exact ⟨ψ.comp (Submodule.inclusion hE), fun v w h => huniq (hψ (Submodule.inclusion hE v)) h,
      fun N hN v => hN _ _ (hψ (Submodule.inclusion hE v))⟩
  · exact ⟨0, fun v w h => absurd ⟨v.val, w, h⟩ hne, fun N _ _ => N.zero_mem⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Cotangent

public section
namespace HodgeAtoms.Stack

/-- If one family maps to generators of the conormal module, every spanning family
of the source does too. The generator test takes place in the first neighbourhood. -/
theorem coneSpecialization_spanImages {A σ τ : Type} [CommRing A] (I : Ideal A)
    {D : Type*} [AddCommGroup D] [Module (A ⧸ I) D]
    (l : D →ₗ[A ⧸ I] I.Cotangent)
    (α : σ → A) (ha : I = Ideal.span (Set.range α))
    (e : σ → D) (he : ∀ i, I.cotangentToQuotientSquare (l (e i)) =
      Ideal.Quotient.mk (I ^ 2) (α i))
    (s : τ → D) (hs : Submodule.span (A ⧸ I) (Set.range s) = ⊤) :
    Submodule.span (A ⧸ I) (Set.range fun i => l (s i)) = ⊤ := by
  let a : σ → I := fun i => ⟨α i, ha.symm ▸ Ideal.subset_span (Set.mem_range_self i)⟩
  have gen : Submodule.span A (Set.range a) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype I)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact ha.symm
  have eq : l ∘ e = I.toCotangent ∘ a :=
    funext fun i => I.cotangentToQuotientSquare_injective (he i)
  have top : Submodule.span (A ⧸ I) (Set.range (l ∘ e)) = ⊤ := by
    apply Submodule.span_eq_top_of_span_eq_top A
    rw [eq, Set.range_comp, ← Submodule.map_span, gen, Submodule.map_top, Ideal.toCotangent_range]
  change Submodule.span (A ⧸ I) (Set.range (l ∘ s)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, hs, ← top, Set.range_comp, ← Submodule.map_span]
  exact le_antisymm (by rw [Submodule.map_span, ← Set.range_comp, top]; exact le_top) (Submodule.map_mono le_top)

end HodgeAtoms.Stack

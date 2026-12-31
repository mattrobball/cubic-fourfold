module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_jet
public import Mathlib.RingTheory.Kaehler.Basic

public section
namespace HodgeAtoms.Stack

/-- Realize prescribed conormal images once the discrepancy factors through the ambient
differentials. Both centre ideals then agree on the first neighbourhood. -/
theorem coneSpecialization_differentialJet {k R A σ : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R) (uv : U ≤ V)
    (γ : σ → R) (gen : U = Ideal.span (Set.range γ))
    (a : R →ₐ[k] A ⧸ I) (hv : V.map a.toRingHom = J.map (Ideal.Quotient.mk I))
    (b : σ → I.Cotangent) (hb : Submodule.span (A ⧸ I) (Set.range b) = ⊤) :
    let p := Ideal.Quotient.factorₐ k (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
    (∀ f : R →ₐ[k] A ⧸ I ^ 2, p.comp f = a →
      ∃ t : KaehlerDifferential k R →ₛₗ[a.toRingHom] I.Cotangent, ∀ i,
        I.cotangentToQuotientSquare (t (KaehlerDifferential.D k R (γ i))) =
          I.cotangentToQuotientSquare (b i) - f (γ i)) →
    ∃ u : R →ₐ[k] A ⧸ I ^ 2, p.comp u = a ∧
      (∀ i, u (γ i) = I.cotangentToQuotientSquare (b i)) ∧
      U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)) ∧
      V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)) := by
  intro p ht
  let q := Ideal.Quotient.mk (I ^ 2)
  let B := I.cotangentToQuotientSquare ∘ b
  have hs (x : A) (y : I.Cotangent) :
      I.cotangentToQuotientSquare (Ideal.Quotient.mk I x • y) =
        q x * I.cotangentToQuotientSquare y := by
    rw [show Ideal.Quotient.mk I x = algebraMap A (A ⧸ I) x from rfl,
      IsScalarTower.algebraMap_smul, map_smul, Algebra.smul_def]
    rfl
  refine coneSpecialization_adjustJet I J le U V uv γ gen a hv B ?_ ?_
  · apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := I.toCotangent_surjective (b i)
      unfold B
      rw [Function.comp_apply, ← hx, Ideal.toCotangent_to_quotient_square]
      exact Ideal.mem_map_of_mem q x.property
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have h : I.toCotangent ⟨x, hx⟩ ∈ Submodule.span (A ⧸ I) (Set.range b) := by rw [hb]; trivial
      suffices ∀ y ∈ Submodule.span (A ⧸ I) (Set.range b),
          I.cotangentToQuotientSquare y ∈ Ideal.span (Set.range B) from this _ h
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Ideal.subset_span ⟨i, rfl⟩
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul r x _ hx =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [hs]
        exact Ideal.mul_mem_left _ _ hx
  · intro f hf
    obtain ⟨t, et⟩ := ht f hf
    let := f.toAlgebra
    have : IsScalarTower k R (A ⧸ I ^ 2) := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    let l : KaehlerDifferential k R →ₗ[R] I.cotangentIdeal :=
      { toFun := fun x => I.cotangentEquivIdeal (t x)
        map_add' := by intros; rw [map_add, map_add]
        map_smul' := by
          intro r x
          apply Subtype.ext
          rw [map_smulₛₗ]
          change I.cotangentToQuotientSquare (a r • t x) = f r * I.cotangentToQuotientSquare (t x)
          have e : p (f r) = a r := DFunLike.congr_fun hf r
          rw [← e]
          obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (f r)
          rw [← hz]
          exact hs z (t x) }
    exact ⟨l.compDer (KaehlerDifferential.D k R), et⟩

end HodgeAtoms.Stack

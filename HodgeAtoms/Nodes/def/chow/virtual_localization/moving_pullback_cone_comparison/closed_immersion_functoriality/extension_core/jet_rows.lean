module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_row

public section
namespace HodgeAtoms.Stack

/-- Transition rows in a frame on an infinitesimal neighbourhood persist under any ambient lift and change of the point's field. -/
theorem coneSpecialization_jetRows {R A S L : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing L]
    (K M : Ideal A) (le : K ≤ M) (u : R →+* A ⧸ K)
    (f : A →+* S) (g : R →+* S) (y : S →+* L)
    (lift : ∀ (x : R) (a : A), u x = Ideal.Quotient.mk K a → g x - f a ∈ K.map f)
    {D : Type*} [AddCommGroup D] [Module A D]
    (d : D →ₛₗ[Ideal.Quotient.mk M] (A ⧸ M)) (v : D →ₛₗ[y.comp f] L)
    {σ τ : Type} [Fintype σ] (e : σ → D) (he : Submodule.span A (Set.range e) = ⊤)
    (a : σ → A) (x : σ → L) (ha : ∀ i, d (e i) = Ideal.Quotient.mk M (a i))
    (hx : ∀ i, v (e i) = x i)
    (b : τ → R) (z : τ → L) (w : τ → D)
    (hb : ∀ j, d (w j) = Ideal.Quotient.factor le (u (b j))) (hz : ∀ j, v (w j) = z j) :
    ∀ j, ∃ h : σ → S, g (b j) - ∑ i, h i * f (a i) ∈ M.map f ∧
      z j = ∑ i, y (h i) * x i := by
  intro j
  obtain ⟨c, ec⟩ := Ideal.Quotient.mk_surjective (u (b j))
  have hc := hb j
  rw [← ec] at hc
  obtain ⟨h, hh, heq⟩ := coneSpecialization_conormalRow M (y.comp f) d v e he a x ha hx
    c (z j) (w j) hc (hz j)
  refine ⟨f ∘ h, ?_, heq⟩
  have h₁ : g (b j) - f c ∈ M.map f := Ideal.map_mono le (lift _ _ ec.symm)
  have h₂ := Ideal.mem_map_of_mem f hh
  rw [map_sub, map_sum] at h₂
  simp only [map_mul] at h₂
  simpa only [sub_add_sub_cancel, Function.comp_apply] using (M.map f).add_mem h₁ h₂

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_extension_closed

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Refine an étale surjection so that its given map to an étale neighbourhood
factors through an open on which the neighbourhood extends to the ambient scheme. -/
theorem exists_etale_extension_over_cover {U P V T X : Scheme.{u}}
    (i : U ⟶ P) [IsClosedImmersion i] (h : V ⟶ U) [Etale h]
    (q : T ⟶ X) [Etale q] [Surjective q] (w : T ⟶ V) :
    ∃ R ∈ Scheme.etaleTopology X, ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), R f →
      ∃ (b : Y ⟶ T) (V₀ P' : Scheme.{u}) (a : V₀ ⟶ V) (j : V₀ ⟶ P') (r : P' ⟶ P)
        (c : Y ⟶ V₀), b ≫ q = f ∧ c ≫ a = b ≫ w ∧ IsOpenImmersion a ∧
          IsClosedImmersion j ∧ Etale r ∧ IsPullback j (a ≫ h) r i := by
  choose V₀ P' a j r ha hv hj hr hpb using exists_etale_extension_of_isClosedImmersion i h
  let D := fun v : V => pullback w (a v)
  let d : ∀ v : V, D v ⟶ X := fun v => pullback.fst w (a v) ≫ q
  have covers : ∀ x : X, ∃ v y, d v y = x := by
    intro x
    obtain ⟨t, rfl⟩ := q.surjective x
    obtain ⟨z, hz⟩ := hv (w t)
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := w) (g := a (w t)) t z hz.symm
    refine ⟨w t, y, ?_⟩
    exact (Scheme.Hom.comp_apply _ q y).trans (congrArg q hy)
  have hd : ∀ v, Etale (d v) := by
    intro v
    let _ := ha v
    dsimp only [d, D]
    infer_instance
  refine ⟨Sieve.ofArrows D d, (Scheme.Cover.mkOfCovers (P := @Etale) V D d covers hd).mem_grothendieckTopology, ?_⟩
  intro Y f hf
  obtain ⟨v, l, hl⟩ := (Sieve.mem_ofArrows_iff D d f).mp hf
  refine ⟨l ≫ pullback.fst w (a v), V₀ v, P' v, a v, j v, r v,
    l ≫ pullback.snd w (a v), (Category.assoc _ _ _).trans hl.symm, ?_, ha v, hj v, hr v, hpb v⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

end HodgeAtoms.Stack

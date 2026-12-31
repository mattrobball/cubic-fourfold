module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A local section contains the boundary of the exceptional fibre. -/
theorem mem_interior_fibre_of_section {X Y V : Scheme.{u}} (r : X ⟶ Y) [IsSeparated r]
    (p : Y) (hp : IsClosed ({p} : Set Y))
    (hi : IsIso (pullback.snd r (Scheme.Opens.ι (⟨{p}ᶜ, hp.isOpen_compl⟩ : Y.Opens))))
    (v : V ⟶ Y) [IsOpenImmersion v] (hv : p ∈ Set.range v)
    (σ : V ⟶ X) (hσ : σ ≫ r = v) (x : X) (hx : r x = p) (hn : x ∉ Set.range σ) :
    x ∈ interior (r ⁻¹' ({p} : Set Y)) := by
  let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have : IsIso (pullback.snd r U.ι) := hi
  have inj (a b : X) (ha : r a ≠ p) (hb : r a = r b) : a = b := by
    have hmem (z : X) (hz : r z ≠ p) : z ∈ Set.range (pullback.fst r U.ι) := by
      rw [Scheme.Pullback.range_fst, U.range_ι]
      exact hz
    obtain ⟨a', rfl⟩ := hmem a ha
    obtain ⟨b', rfl⟩ := hmem b (hb ▸ ha)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hb
    exact congrArg (pullback.fst r U.ι)
      ((pullback.snd r U.ι).isOpenEmbedding.injective (U.ι.isOpenEmbedding.injective hb))
  let j := pullback.fst r v
  let k := pullback.snd r v
  let l := pullback.lift σ (𝟙 V) (show σ ≫ r = 𝟙 V ≫ v by rw [hσ, Category.id_comp])
  have hj : l ≫ j = σ := pullback.lift_fst _ _ _
  have hk : l ≫ k = 𝟙 V := pullback.lift_snd _ _ _
  have : IsClosedImmersion l := l.isClosedImmersion_of_comp_eq_id hk
  have hxc : x ∈ Set.range j := by
    dsimp only [j]
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hx]
    exact hv
  obtain ⟨z, rfl⟩ := hxc
  have hnz : z ∉ Set.range l := by
    rintro ⟨y, rfl⟩
    exact hn ⟨y, by rw [← Scheme.Hom.comp_apply, hj]⟩
  refine interior_maximal ?_ (j.isOpenEmbedding.isOpenMap _
    l.isClosedEmbedding.isClosed_range.isOpen_compl) ⟨z, hnz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  change r (j w) = p
  by_contra h
  have he : j w = σ (k w) := by
    apply inj _ _ h
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσ]
    exact congrArg (fun f : pullback r v ⟶ Y => f w) pullback.condition
  apply hw
  refine ⟨k w, j.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, hj, he]

end HodgeAtoms.Stack

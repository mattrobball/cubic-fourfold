module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.LinearAlgebra.Span.Basic

public section

namespace HodgeAtoms

universe u

/-- Annihilator finish for the localization uniqueness argument: if an ideal `I`
annihilates `z`, each `g i` has a power annihilating `z`, and the `g i` together
with `I` generate the unit ideal, then `z = 0` (any maximal ideal containing the
annihilator of `z` would contain `I` and every `g i`). -/
theorem weaklyRegularTopExtLocalizedFamily_annihilator
    {A : Type u} [CommRing A] {n : ℕ} {M : Type u} [AddCommGroup M] [Module A M]
    (z : M) (I : Ideal A) (g : Fin n → A)
    (hcover : Ideal.span (Set.range g) ⊔ I = ⊤)
    (hI : ∀ a ∈ I, a • z = 0)
    (hper : ∀ i, ∃ k : ℕ, (g i) ^ k • z = 0) :
    z = 0 := by
  by_contra hz0
  set Ann : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M z) with hAnnDef
  have hmemAnn : ∀ a : A, a ∈ Ann ↔ a • z = 0 := by
    intro a
    simp [hAnnDef, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  have hAnn_ne : Ann ≠ ⊤ := by
    intro htop
    have hmem : (1 : A) ∈ Ann := htop.symm ▸ trivial
    rw [hmemAnn] at hmem
    simp only [one_smul] at hmem
    exact hz0 hmem
  obtain ⟨𝔪, h𝔪max, hAnn_le⟩ := Ideal.ne_top_iff_exists_maximal.mp hAnn_ne
  have h𝔪prime : 𝔪.IsPrime := h𝔪max.isPrime
  have hI_le : I ≤ Ann := fun a ha => (hmemAnn a).mpr (hI a ha)
  have hIm : I ≤ 𝔪 := hI_le.trans hAnn_le
  have hgim : ∀ i, g i ∈ 𝔪 := by
    intro i
    obtain ⟨k, hk⟩ := hper i
    have hmem : (g i) ^ k ∈ 𝔪 := hAnn_le ((hmemAnn _).mpr hk)
    exact h𝔪prime.mem_of_pow_mem k hmem
  have htop_le : (⊤ : Ideal A) ≤ 𝔪 := by
    rw [← hcover]
    apply sup_le _ hIm
    rw [Ideal.span_le]
    exact Set.range_subset_iff.mpr hgim
  exact h𝔪max.ne_top (eq_top_iff.mpr htop_le)

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization
import all HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization

public section

namespace HodgeAtoms

/-- Membership criterion for `degreeNLocalization`: an element of `A_f` lies in the
degree-`n` piece iff it is a fraction `a / f ^ r` with `a` homogeneous of degree
`(d : ℤ) = n + r * m`. -/
theorem mem_degreeNLocalization_iff {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) {c : Localization.Away f} :
    c ∈ degreeNLocalization 𝒜 hf hm n ↔
      ∃ (r d : ℕ), (d : ℤ) = n + (r * m : ℕ) ∧
        ∃ a : A, a ∈ 𝒜 d ∧ c = Localization.mk a
          (⟨f ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers f) :=
  Iff.rfl

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Basic
public section

/-- A nonzero constant coefficient is excluded from `x`; its support therefore has a positive
energy gap when the energy is positive away from zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.support_energy_gap"]
theorem support_energy_gap
    {M A : Type*} [AddCommMonoid M] [CommRing A]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (x : TauCeti.NovikovSeries A M energy)
    (hx0 : x.coeff 0 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β : M, x.coeff β ≠ 0 → ε ≤ energy β := by
  classical
  have hfb : Set.Finite {β : M | energy β ≤ 1 ∧ x.coeff β ≠ 0} :=
    (x.finite_le 1).subset fun _ h => ⟨h.2, h.1⟩
  let s : Finset M := hfb.toFinset
  by_cases hs : s.Nonempty
  · obtain ⟨γ, hγs⟩ := hs
    let t : Finset ℝ := s.image energy
    have ht : t.Nonempty := ⟨energy γ, Finset.mem_image.mpr ⟨γ, hγs, rfl⟩⟩
    have hγdata : energy γ ≤ 1 ∧ x.coeff γ ≠ 0 :=
      hfb.mem_toFinset.mp hγs
    have hγne : γ ≠ 0 := by
      intro hγ0
      subst γ
      exact hγdata.2 (by simp [hx0])
    let ε : ℝ := t.min' ht
    have hεpos : 0 < ε := by
      have hεmem : ε ∈ t := Finset.min'_mem t ht
      rcases Finset.mem_image.mp hεmem with ⟨δ, hδs, hδε⟩
      have hδdata : energy δ ≤ 1 ∧ x.coeff δ ≠ 0 :=
        hfb.mem_toFinset.mp hδs
      have hδne : δ ≠ 0 := by
        intro hδ0
        subst δ
        exact hδdata.2 (by simp [hx0])
      calc 0 < energy δ := positive δ hδne
        _ = ε := hδε
    have hεleone : ε ≤ 1 := by
      have hεleγ : ε ≤ energy γ :=
        Finset.min'_le t (energy γ) (Finset.mem_image.mpr ⟨γ, hγs, rfl⟩)
      exact hεleγ.trans hγdata.1
    refine ⟨ε, hεpos, ?_⟩
    intro β hβ
    by_cases hβle : energy β ≤ 1
    · have hβs : β ∈ s :=
      hfb.mem_toFinset.mpr ⟨hβle, hβ⟩
      exact Finset.min'_le t (energy β) (Finset.mem_image.mpr ⟨β, hβs, rfl⟩)
    · exact hεleone.trans (le_of_lt (lt_of_not_ge hβle))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro β hβ
    apply le_of_not_gt
    intro hlt
    have hβs : β ∈ s :=
      hfb.mem_toFinset.mpr ⟨le_of_lt hlt, hβ⟩
    exact hs ⟨β, hβs⟩

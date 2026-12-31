module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Noetherian.Nilpotent

public section

open AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.homeomorphic_closed_immersion_nilpotent_kernel"]
theorem HodgeAtoms.homeomorphic_closed_immersion_kernel_is_nilpotent
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [IsNoetherian Z] [IsNoetherian X] :
    ∃ n : ℕ, 0 < n ∧ i.ker ^ n = ⊥ := by
  have hker_support : i.ker.support = ⊤ := by
    apply le_antisymm le_top
    intro x hx
    apply i.range_subset_ker_support
    obtain ⟨z, rfl⟩ := hhomeo.surjective x
    exact ⟨z, rfl⟩
  have hker_radical : i.ker.radical = X.nilradical := by
    calc
      i.ker.radical = Scheme.IdealSheafData.vanishingIdeal i.ker.support :=
        (Scheme.IdealSheafData.vanishingIdeal_support).symm
      _ = X.nilradical := by
        rw [hker_support, Scheme.IdealSheafData.vanishingIdeal_top]
  classical
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  let V (j : 𝒰.I₀) : X.affineOpens :=
    ⟨Scheme.Hom.opensRange (𝒰.f j), isAffineOpen_opensRange _⟩
  have hV : (⨆ j, (V j).1) = ⊤ := by
    apply top_unique
    intro x hx
    have hx' : x ∈ ⋃ j, Set.range ⇑(𝒰.f j) := by
      rw [𝒰.iUnion_range]
      exact Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨j, show x ∈ (V j).1 from by simpa [V] using hj⟩
  have hloc (j : 𝒰.I₀) : ∃ n : ℕ, (i.ker.ideal (V j)) ^ n = ⊥ := by
    let hring : IsNoetherianRing Γ(X, V j) :=
      IsLocallyNoetherian.component_noetherian (V j)
    have hrad : (i.ker.ideal (V j)).radical = (⊥ : Ideal Γ(X, V j)).radical := by
      simpa [Scheme.nilradical, Scheme.IdealSheafData.radical] using
        congrArg (fun J : Scheme.IdealSheafData X => J.ideal (V j)) hker_radical
    have hle : i.ker.ideal (V j) ≤ nilradical Γ(X, V j) := by
      change i.ker.ideal (V j) ≤ (⊥ : Ideal Γ(X, V j)).radical
      exact (Scheme.IdealSheafData.le_radical (i.ker) (V j)).trans (le_of_eq hrad)
    have hfg : (i.ker.ideal (V j)).FG :=
      (isNoetherianRing_iff_ideal_fg _).mp hring _
    exact (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2 hle
  choose n hn using hloc
  let N : ℕ := Finset.univ.sup n
  have hnN (j : 𝒰.I₀) : n j ≤ N := Finset.le_sup (Finset.mem_univ j)
  have hpow (j : 𝒰.I₀) : (i.ker.ideal (V j)) ^ (N + 1) = ⊥ := by
    exact pow_eq_zero_of_le (Nat.le_succ_of_le (hnN j)) (hn j)
  have hglobal : i.ker ^ (N + 1) = ⊥ :=
    Scheme.IdealSheafData.ext_of_iSup_eq_top V hV fun j => by
      simpa using hpow j
  exact ⟨N + 1, Nat.zero_lt_succ _, hglobal⟩

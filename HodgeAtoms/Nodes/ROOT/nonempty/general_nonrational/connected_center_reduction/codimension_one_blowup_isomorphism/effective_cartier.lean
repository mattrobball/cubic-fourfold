module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Hironaka.Scheme.IdealSheaf.Invertible
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier.regular_local_ideal_regular_generator

public section

open scoped AlgebraicGeometry

/-- On a Noetherian regular scheme, a closed subscheme whose associated points are all
codimension-one generic points is an effective Cartier divisor.  The conclusion spells out
the local criterion: its ideal is generated near every point of its support by a
non-zero-divisor. -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier"]
theorem HodgeAtoms.effective_cartier
    (Y : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsNoetherian Y]
    (hregular : ∀ x : Y, IsRegularLocalRing (Y.presheaf.stalk x))
    (I : Y.IdealSheafData)
    (hnoEmbedded : ∀ U : Y.affineOpens,
      ∀ p ∈ Submodule.associatedPrimes
        (⊥ : Submodule (Γ(Y, U)) (Γ(Y, U) ⧸ I.ideal U)),
        p ∈ (I.ideal U).minimalPrimes)
    (hcodim : ∀ U : Y.affineOpens, ∀ p ∈ (I.ideal U).minimalPrimes,
      p.height = 1) :
    ∀ x : Y, x ∈ I.supportSet →
      ∃ U : Y.affineOpens, x ∈ U.1 ∧
        ∃ f : Γ(Y, U), I.ideal U = Ideal.span ({f} : Set (Γ(Y, U))) ∧ IsRegular f := by
  have hinv : I.IsInvertible :=
    AlgebraicGeometry.Scheme.IdealSheafData.isInvertible_of_forall_stalkIdeal_eq_span I (by
      intro x
      obtain ⟨_, ⟨V, hV, rfl⟩, hxU, _⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      let U : Y.affineOpens := ⟨V, hV⟩
      let A := Γ(Y, U)
      let S := Y.presheaf.stalk x
      let :=  Y.presheaf.algebra_section_stalk ⟨x, hxU⟩
      let p := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
      have : IsLocalization p.primeCompl S := U.2.isLocalization_stalk ⟨x, hxU⟩
      have : IsNoetherianRing A := AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
      have : IsRegularLocalRing S := hregular x
      let K : Ideal S := (I.ideal U).localized' S p.primeCompl (Algebra.linearMap A S)
      have hK : K = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) x := by
        rw [I.stalkIdeal_eq_map_germ U hxU]
        exact Ideal.localized'_eq_map S p.primeCompl (I.ideal U)
      have hAss : ∀ q ∈ Submodule.associatedPrimes (⊥ : Submodule S (S ⧸ K)),
          q.height = 1 := by
        intro q hq
        let f := (I.ideal U).toLocalizedQuotient' S p.primeCompl (Algebra.linearMap A S)
        have hq' : q ∈ associatedPrimes S (S ⧸ K) := hq
        have hass := Module.associatedPrimes.comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
          p.primeCompl f q hq' (IsNoetherian.noetherian _)
        have hh := hcodim U _ (hnoEmbedded U _ hass)
        exact (IsLocalization.height_under p.primeCompl q).symm.trans hh
      obtain ⟨a, ha, hreg⟩ := HodgeAtoms.regularLocalIdeal_regularGenerator S K hAss
      exact ⟨a, hreg.mem_nonZeroDivisors, hK.symm.trans ha⟩)
  intro x _
  obtain ⟨U, hxU, f, hf, hI⟩ := hinv x
  refine ⟨U, hxU, f, hI, ?_⟩
  exact (isRegular_iff_mem_nonZeroDivisors).2 hf

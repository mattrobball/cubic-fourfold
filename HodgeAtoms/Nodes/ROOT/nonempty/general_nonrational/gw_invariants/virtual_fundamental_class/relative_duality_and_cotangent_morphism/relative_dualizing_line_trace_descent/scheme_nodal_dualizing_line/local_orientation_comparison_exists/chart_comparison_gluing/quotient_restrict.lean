module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.BeauvilleLaszloGlueingProperties
public section
namespace HodgeAtoms
open CategoryTheory AlgebraicGeometry
universe u

/-- Restricting a surjection `π : P → L` along a ring map `L → L'` whose `Spec` map is an
open immersion with range the basic open of `π k` gives a surjection from the localization
`Localization.Away k` to `L'`, cartesian over `Spec.map π` and the localization map. -/
theorem commonRefinement_quotient_restrict
    {P L L' : Type u} [CommRing P] [CommRing L] [CommRing L']
    (π : P →+* L) (hπ : Function.Surjective π) (k : P) (φ : L →+* L')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (hrange : (Spec.map (CommRingCat.ofHom φ)).opensRange =
      (PrimeSpectrum.basicOpen (π k) : (Spec (CommRingCat.of L)).Opens)) :
    ∃ π' : Localization.Away k →+* L', Function.Surjective π' ∧
      IsPullback (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom π'))
        (Spec.map (CommRingCat.ofHom π))
        (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))) ∧
      ∀ a : P, π' (algebraMap P (Localization.Away k) a) = φ (π a) := by
  letI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))) := by
    simpa using IsOpenImmersion.of_isLocalization (R := P)
      (S := Localization.Away k) k
  have hjrange : (Spec.map (CommRingCat.ofHom
        (algebraMap P (Localization.Away k)))).opensRange =
      (PrimeSpectrum.basicOpen k : (Spec (CommRingCat.of P)).Opens) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
      refine (PrimeSpectrum.mem_basicOpen k p).mpr ?_
      rw [← hq]
      intro hmem
      have hmem2 : algebraMap P (Localization.Away k) k ∈ q.asIdeal := hmem
      have hunit : IsUnit (algebraMap P (Localization.Away k) k) :=
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away k) k
      exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hmem2 hunit)
    · intro hp
      have hp : k ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen k p).mp hp
      have hmem : p ∈ Set.range
          (PrimeSpectrum.comap (algebraMap P (Localization.Away k))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away k) k]
        exact hp
      obtain ⟨q, hq⟩ := hmem
      refine Scheme.Hom.mem_opensRange.mpr ⟨q, ?_⟩
      have hq2 : PrimeSpectrum.comap (algebraMap P (Localization.Away k)) q = p := hq
      rw [← hq2]
      rfl
  have hpre : (Spec.map (CommRingCat.ofHom π)) ⁻¹ᵁ
        (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))).opensRange =
      (Spec.map (CommRingCat.ofHom φ)).opensRange := by
    rw [hrange, hjrange]
    ext p
    simp only [Scheme.Hom.mem_preimage, PrimeSpectrum.mem_basicOpen]
    exact Iff.rfl
  have hsub : Set.range ⇑(Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom π)) ⊆
      Set.range ⇑(Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))) := by
    intro z hz
    obtain ⟨w, hw⟩ := hz
    have hmem : (Spec.map (CommRingCat.ofHom φ)) w ∈
        (Spec.map (CommRingCat.ofHom φ)).opensRange :=
      Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩
    have hmem2 : (Spec.map (CommRingCat.ofHom φ)) w ∈
        (Spec.map (CommRingCat.ofHom π)) ⁻¹ᵁ
          (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))).opensRange := by
      rw [hpre]
      exact hmem
    have hz1 : z ∈ (Spec.map (CommRingCat.ofHom
        (algebraMap P (Localization.Away k)))).opensRange := by
      rw [← hw, Scheme.Hom.comp_apply]
      simpa only [Scheme.Hom.mem_preimage] using hmem2
    obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz1
    exact ⟨x, hx⟩
  set g := IsOpenImmersion.lift
    (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k))))
    (Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom π)) hsub with hgdef
  have hgfac : g ≫ Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k))) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom π) :=
    IsOpenImmersion.lift_fac _ _ _
  have hsq0 : IsPullback g (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k))))
      (Spec.map (CommRingCat.ofHom π)) :=
    IsOpenImmersion.isPullback g (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k))))
      (Spec.map (CommRingCat.ofHom π)) hgfac.symm hpre
  have hsq : IsPullback (Spec.map (CommRingCat.ofHom φ)) g
      (Spec.map (CommRingCat.ofHom π))
      (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k)))) := hsq0.flip
  let π' : Localization.Away k →+* L' := (Spec.preimage g).hom
  have hgSpec : Spec.map (CommRingCat.ofHom π') = g := Spec.map_preimage g
  have hqclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    (Stacks.BeauvilleLaszlo.isClosedImmersion_SpecMap_iff _).mpr hπ
  have hgclosed : IsClosedImmersion g := MorphismProperty.of_isPullback hsq hqclosed
  have hπ'surj : Function.Surjective π' := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom π')) := by
      rw [hgSpec]
      exact hgclosed
    exact (Stacks.BeauvilleLaszlo.isClosedImmersion_SpecMap_iff _).mp h1
  have hident : ∀ a : P, π' (algebraMap P (Localization.Away k) a) = φ (π a) := by
    intro a
    have hSpecEq : Spec.map (CommRingCat.ofHom
          (π'.comp (algebraMap P (Localization.Away k)))) =
        Spec.map (CommRingCat.ofHom (φ.comp π)) := by
      calc Spec.map (CommRingCat.ofHom
              (π'.comp (algebraMap P (Localization.Away k))))
          = g ≫ Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away k))) := by
            simp only [CommRingCat.ofHom_comp, Spec.map_comp, hgSpec]
        _ = Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom π) := hgfac
        _ = Spec.map (CommRingCat.ofHom (φ.comp π)) := by
            simp only [CommRingCat.ofHom_comp, Spec.map_comp]
    have hHom := Spec.map_injective hSpecEq
    have ha := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) a
    simpa using ha
  refine ⟨π', hπ'surj, ?_, hident⟩
  rw [hgSpec]
  exact hsq

end HodgeAtoms

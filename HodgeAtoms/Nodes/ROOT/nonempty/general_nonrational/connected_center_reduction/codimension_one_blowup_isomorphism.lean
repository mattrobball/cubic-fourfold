module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Hironaka.Algebra.Local.Regular
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

public section

open CategoryTheory AlgebraicGeometry

/-- A smooth closed subscheme has no embedded points: on each affine open of the ambient scheme,
every associated prime of its quotient ring is minimal over its defining ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.smooth_connected_center_no_embedded_points"]
theorem HodgeAtoms.smooth_connected_center_no_embedded_points
    (Y : Scheme) [IsNoetherian Y]
    (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (I : Y.IdealSheafData)
    [Smooth (I.subschemeι ≫ f)] :
    ∀ U : Y.affineOpens,
      ∀ p ∈ Submodule.associatedPrimes
        (⊥ : Submodule (Γ(Y, U)) (Γ(Y, U) ⧸ I.ideal U)),
        p ∈ (I.ideal U).minimalPrimes := by
  have hregular : ∀ z : I.subscheme,
      IsRegularLocalRing (I.subscheme.presheaf.stalk z) :=
    (smooth_over_field_regular ℂ I.subscheme (I.subschemeι ≫ f)).2
  have hredStalk : ∀ z : I.subscheme,
      _root_.IsReduced (I.subscheme.presheaf.stalk z) := by
    intro z
    have hreg : IsRegularLocalRing (I.subscheme.presheaf.stalk z) := hregular z
    have hdom : IsDomain (I.subscheme.presheaf.stalk z) :=
      IsLocalRing.isDomain_of_isRegularLocalRing _
    infer_instance
  have hredSub : IsReduced I.subscheme := by
    exact @isReduced_of_isReduced_stalk I.subscheme hredStalk
  intro U p hp
  let R := Γ(Y, U)
  let J := I.ideal U
  let Q := R ⧸ J
  have hnoethR : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have hnoethQ : IsNoetherianRing Q := inferInstance
  have hredQ : IsReduced Q := by
    have hredOpen : _root_.IsReduced (Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) :=
      hredSub.component_reduced _
    let e := (I.subschemeObjIso U).commRingCatIsoToRingEquiv
    constructor
    intro a ha
    apply e.symm.injective
    rw [map_zero]
    exact hredOpen.eq_zero _ (ha.map e.symm.toRingHom)
  have hp' : (⊥ : Submodule R Q).IsAssociatedPrime p := hp
  rw [Submodule.isAssociatedPrime_iff] at hp'
  obtain ⟨hpPrime, x, hpx⟩ := hp'
  have hx : x ≠ 0 := by
    intro hx
    subst x
    have htop : p = ⊤ := by
      rw [hpx]
      ext a
      simp [Submodule.colon]
    exact hpPrime.ne_top htop
  have hJp : J ≤ p := by
    intro a ha
    rw [hpx, Submodule.mem_colon_singleton]
    simp only [Submodule.mem_bot, Algebra.smul_def]
    rw [Ideal.Quotient.algebraMap_eq J, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      zero_mul]
  have hradbot : (⊥ : Ideal Q).radical = ⊥ :=
    @Ideal.radical_bot_of_isReduced Q _ hredQ
  have hxnot : x ∉ (⊥ : Ideal Q).radical := by
    rw [hradbot]
    exact hx
  have hnotall : ¬ ∀ q ∈ (⊥ : Ideal Q).minimalPrimes, x ∈ q := by
    intro hall
    apply hxnot
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.mpr hall
  push Not at hnotall
  obtain ⟨q, hq, hxq⟩ := hnotall
  have hmap : p.map (Ideal.Quotient.mk J) ≤ q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    have hax : a • x = 0 := by
      rw [hpx, Submodule.mem_colon_singleton] at ha
      simpa using ha
    have hmul : (Ideal.Quotient.mk J a) * x ∈ q := by
      have hmul0 : (Ideal.Quotient.mk J a) * x = 0 := by
        change (algebraMap R Q a) * x = 0
        simpa only [Algebra.smul_def] using hax
      rw [hmul0]
      exact q.zero_mem
    exact (hq.1.1.mem_or_mem hmul).resolve_right hxq
  have hmapEq : p.map (Ideal.Quotient.mk J) = q := by
    apply le_antisymm hmap
    have hpmap : (p.map (Ideal.Quotient.mk J)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]
        exact hJp)
    exact hq.2 ⟨hpmap, bot_le⟩ hmap
  have hpEq : p = q.comap (Ideal.Quotient.mk J) := by
    have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ p := by
      rw [Ideal.mk_ker]
      exact hJp
    calc
      p = p ⊔ RingHom.ker (Ideal.Quotient.mk J) := (sup_eq_left.mpr hker).symm
      _ = (p.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := by
        rw [Ideal.comap_map_of_surjective (f := Ideal.Quotient.mk J)
          Ideal.Quotient.mk_surjective p,
          RingHom.ker_eq_comap_bot]
      _ = q.comap (Ideal.Quotient.mk J) := by rw [hmapEq]
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨q, hq, hpEq.symm⟩

/-- For a smooth connected complex scheme and a smooth connected proper closed subscheme of
codimension one, the center ideal is invertible and its blow-up morphism is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism"]
theorem HodgeAtoms.codimension_one_blowup_isomorphism
    (Y : Scheme) [IsNoetherian Y] [ConnectedSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) [Smooth f]
    (I : Y.IdealSheafData)
    [Smooth (I.subschemeι ≫ f)] [ConnectedSpace I.subscheme]
    (_hproper : I.supportSet ≠ Set.univ)
    (hcodim : ∀ U : Y.affineOpens, ∀ p ∈ (I.ideal U).minimalPrimes,
      p.height = 1) :
    I.IsInvertible ∧
      IsIso ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup Y I).2.1) := by
  have hregular : ∀ x : Y, IsRegularLocalRing (Y.presheaf.stalk x) :=
    (smooth_over_field_regular ℂ Y f).2
  have hnoEmbedded :=
    HodgeAtoms.smooth_connected_center_no_embedded_points Y f I
  have hcartier := HodgeAtoms.effective_cartier Y hregular I hnoEmbedded hcodim
  have hinvertible : I.IsInvertible := by
    intro x
    by_cases hx : x ∈ I.supportSet
    · obtain ⟨U, hxU, g, hIg, hreg⟩ := hcartier x hx
      exact ⟨U, hxU, g, (isRegular_iff_mem_nonZeroDivisors).1 hreg, hIg⟩
    · obtain ⟨_, ⟨V, hV, rfl⟩, hxU, _⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      let U : Y.affineOpens := ⟨V, hV⟩
      have hnotZero : ¬ x ∈ Y.zeroLocus (U := U.1) (I.ideal U) := by
        intro hz
        exact hx ((I.mem_supportSet_iff_of_mem hxU).2 hz)
      rw [Scheme.mem_zeroLocus_iff] at hnotZero
      push Not at hnotZero
      obtain ⟨a, ha, hxa⟩ := hnotZero
      let _ := U.2.isLocalization_basicOpen a
      have hunit : IsUnit (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) a) :=
        IsLocalization.Away.algebraMap_isUnit a
      have hone : 1 ∈ (I.ideal U).map
          (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a)) := by
        have hmem : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) a ∈
            (I.ideal U).map (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a)) :=
          Ideal.mem_map_of_mem _ ha
        have hmul : (↑hunit.unit⁻¹ : Γ(Y, Y.basicOpen a)) *
            algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) a ∈
              (I.ideal U).map (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a)) :=
          Ideal.mul_mem_left _ _ hmem
        simpa [hunit.unit_spec] using hmul
      have htop : (I.ideal U).map
          (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a)) = ⊤ :=
        (Ideal.eq_top_iff_one _).2 hone
      refine ⟨Y.affineBasicOpen a, hxa, 1, one_mem _, ?_⟩
      rw [Scheme.IdealSheafData.ideal_affineBasicOpen_eq_map, htop]
      exact Ideal.span_singleton_one.symm
  have heffective : I.IsEffectiveCartierIdeal :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I).2 hinvertible
  refine ⟨hinvertible, ?_⟩
  exact Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible I
    ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I).1 heffective)

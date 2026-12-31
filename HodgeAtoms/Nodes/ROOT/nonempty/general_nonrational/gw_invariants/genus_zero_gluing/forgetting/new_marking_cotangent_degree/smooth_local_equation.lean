module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
public import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.PerfectFibreBands
public import Hironaka.Scheme.IdealSheaf.StalkIdeal

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A closed point in the smooth locus of a prestable curve over an algebraically closed field
has a discrete valuation ring as local ring. -/
theorem isDVR_stalk_of_mem_smoothLocus {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (ρ : X ⟶ Spec (.of K)) [PrestableFamily ρ]
    (x : X) (hx : x ∈ ρ.smoothLocus) (hclosed : IsClosed ({x} : Set X)) :
    ∃ _ : IsDomain (X.presheaf.stalk x),
      IsDiscreteValuationRing (X.presheaf.stalk x) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hdimX := (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily ρ)
  have hreg : IsRegularLocalRing (X.presheaf.stalk x) := by
    have h := Stacks.Root.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
      (ρ.smoothLocus.ι ≫ ρ) ⟨x, hx⟩
    exact IsRegularLocalRing.of_ringEquiv
      (ρ.smoothLocus.stalkIso ⟨x, hx⟩).commRingCatIsoToRingEquiv
  haveI hdom : IsDomain (X.presheaf.stalk x) := TauCeti.IsRegularLocalRing.isDomain
  refine ⟨hdom, ?_⟩
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
    haveI : PureRelativeDimension 1 ρ := inferInstance
    refine (Stacks.AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim x).trans ?_
    refine (topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) ρ).trans ?_
    have h0 : topologicalKrullDim (Spec (CommRingCat.of K)) = 0 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (CommRingCat.of K)).trans
        (ringKrullDim_eq_zero_of_field K)
    rw [h0, zero_add]
    exact le_of_eq Nat.cast_one
  -- Find a non-generic point specializing to `x`, from an irreducible component through `x`.
  have hcomp : ∃ E ∈ irreducibleComponents X, x ∈ E := by
    have hxU : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ x
    exact Set.mem_sUnion.mp hxU
  obtain ⟨E, hE, hxE⟩ := hcomp
  set z : X := hE.1.genericPoint
  have hclE : E = closure ({z} : Set X) :=
    (hE.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E hE)).symm
  have hz : z ⤳ x := by
    rw [specializes_iff_mem_closure, ← hclE]
    exact hxE
  have hzx : z ≠ x := by
    intro hzx
    have hdimE : topologicalKrullDim E = 1 := by
      have h2 := Stacks.TopologicalSpace.Equidimensional.topologicalKrullDim_eq_of_mem_irreducibleComponents
        hdimX.2 hE
      rw [h2]
      exact hdimX.1
    have hEeq : E = {x} := by
      rw [hclE, hzx, hclosed.closure_eq]
    rw [hEeq, Stacks.AlgebraicGeometry.topologicalKrullDim_singleton] at hdimE
    exact absurd hdimE (by decide)
  have hdim0 : ¬ ringKrullDim (X.presheaf.stalk x) ≤ 0 := by
    intro h0
    have : Ring.KrullDimLE 0 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr (by simpa using h0)
    have hfield : IsField (X.presheaf.stalk x) := Ring.KrullDimLE.isField_of_isDomain
    have hmem : z ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz
    obtain ⟨q, hq⟩ := hmem
    have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
    have hcl : q = IsLocalRing.closedPoint (X.presheaf.stalk x) := by
      refine PrimeSpectrum.ext ?_
      change q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x)
      rw [hm, eq_bot_iff, ← hm]
      exact IsLocalRing.le_maximalIdeal q.isPrime.ne_top
    exact hzx (by rw [← hq, hcl, Scheme.fromSpecStalk_closedPoint])
  have h1 : ∀ d : WithBot ℕ∞, d ≤ 1 → ¬ d ≤ 0 → d = 1 := by
    intro d h1 h0
    induction d with
    | bot => exact absurd bot_le h0
    | coe e =>
      induction e with
      | top => exact absurd (WithBot.coe_le_coe.mp (show ((⊤ : ℕ∞) : WithBot ℕ∞) ≤
          ((1 : ℕ∞) : WithBot ℕ∞) from h1)) (by simp)
      | coe k =>
        have hk1 : k ≤ 1 := by exact_mod_cast h1
        have hk0 : ¬ k ≤ 0 := fun h => h0 (by exact_mod_cast h)
        have : k = 1 := by omega
        subst this
        rfl
  exact (TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one
    (R := X.presheaf.stalk x)).mpr (h1 _ hdim hdim0)

/-- At a marked point of a pointed prestable curve over an algebraically closed field, the
marking ideal is locally principal near the marked point, with generator a local uniformizer. -/
theorem exists_local_equation_of_marking {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n) :
    let c := P.marking i (IsLocalRing.closedPoint K)
    ∃ (U : P.total.Opens) (hU : IsAffineOpen U) (hcU : c ∈ U) (x : Γ(P.total, U)),
      U ≤ P.toBase.smoothLocus ∧
      (P.marking i).ker.ideal ⟨U, hU⟩ = Ideal.span {x} ∧
      Irreducible ((P.total.presheaf.germ U c hcU).hom x) ∧
      c ∈ P.total.zeroLocus (U := U) {x} ∧
      ∀ y : P.total, y ∈ U → y ∈ P.total.zeroLocus (U := U) {x} → y = c := by
  intro c
  let I : P.total.IdealSheafData := (P.marking i).ker
  have hIrel : I.IsRelativeEffectiveCartier P.toBase :=
    P.isRelativeEffectiveCartier_ker_marking i
  have hI : I.IsEffectiveCartier := hIrel.isEffectiveCartier
  have hcSmooth : c ∈ P.toBase.smoothLocus :=
    P.range_marking_subset_smoothLocus i ⟨IsLocalRing.closedPoint K, rfl⟩
  obtain ⟨U0, hU0le, hcU0, x, hxreg, hideal⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.exists_eq_span_singleton_le
      (I := I) hI P.toBase.smoothLocus hcSmooth
  have hrange : Set.range (P.marking i) = {c} := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      have hs : s = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hs]
      exact Set.mem_singleton _
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨IsLocalRing.closedPoint K, hy.symm⟩
  have hclosedrange : IsClosed ({c} : Set P.total) := by
    have h := IsClosedImmersion.isClosedEmbedding (P.marking i)
    have hrangeClosed : IsClosed (Set.range (P.marking i)) := h.isClosed_range
    rwa [hrange] at hrangeClosed
  obtain ⟨hdom, hDVR⟩ :=
    isDVR_stalk_of_mem_smoothLocus P.toBase c hcSmooth hclosedrange
  haveI : IsDomain (P.total.presheaf.stalk c) := hdom
  haveI : IsDiscreteValuationRing (P.total.presheaf.stalk c) := hDVR
  have hstalk : I.stalkIdeal c = Ideal.span {(P.total.presheaf.germ U0.1 c hcU0).hom x} := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_eq_map_germ I U0 hcU0, hideal,
      Ideal.map_span, Set.image_singleton]
  have hfieldStalk : IsField
      (((Spec (.of K)).presheaf.stalk (IsLocalRing.closedPoint K))) :=
    Stacks.AlgebraicGeometry.isField_stalk_Spec_field K (IsLocalRing.closedPoint K)
  letI : Field (((Spec (.of K)).presheaf.stalk (IsLocalRing.closedPoint K))) :=
    hfieldStalk.toField
  have hker_raw := Scheme.Hom.ker_stalkMap_of_isClosedImmersion (P.marking i)
    (IsLocalRing.closedPoint K)
  have hker : RingHom.ker ((P.marking i).stalkMap (IsLocalRing.closedPoint K)).hom =
      Ideal.span {(P.total.presheaf.germ U0.1 c hcU0).hom x} := by
    rw [hker_raw]
    exact hstalk
  have hsurj : Function.Surjective ((P.marking i).stalkMap (IsLocalRing.closedPoint K)).hom :=
    Scheme.Hom.stalkMap_surjective (P.marking i) (IsLocalRing.closedPoint K)
  have hmax : RingHom.ker ((P.marking i).stalkMap (IsLocalRing.closedPoint K)).hom =
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk c) :=
    IsLocalRing.ker_eq_maximalIdeal
      ((P.marking i).stalkMap (IsLocalRing.closedPoint K)).hom hsurj
  have hspanmax : Ideal.span {(P.total.presheaf.germ U0.1 c hcU0).hom x} =
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk c) := hker.symm.trans hmax
  have hgerm_mem : (P.total.presheaf.germ U0.1 c hcU0).hom x ∈
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk c) := by
    rw [← hspanmax]
    exact Ideal.mem_span_singleton_self _
  have hgerm_ne : (P.total.presheaf.germ U0.1 c hcU0).hom x ≠ 0 := by
    intro hzero
    have hbot : Ideal.span {(P.total.presheaf.germ U0.1 c hcU0).hom x} = ⊥ := by
      rw [hzero, Ideal.span_singleton_eq_bot]
    rw [hbot] at hspanmax
    exact (IsDiscreteValuationRing.not_a_field (P.total.presheaf.stalk c)) hspanmax.symm
  have hirr : Irreducible ((P.total.presheaf.germ U0.1 c hcU0).hom x) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hgerm_ne hspanmax.symm
  refine ⟨U0.1, U0.2, hcU0, x, hU0le, hideal, hirr, ?_, ?_⟩
  · -- `c` lies in the zero locus of `x`.
    rw [Scheme.zeroLocus_def]
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, forall_eq]
    intro hmem
    have hunit : IsUnit ((P.total.presheaf.germ U0.1 c hcU0).hom x) :=
      (AlgebraicGeometry.Scheme.mem_basicOpen (X := P.total) (f := x) c hcU0).mp hmem
    have hnonunit : (P.total.presheaf.germ U0.1 c hcU0).hom x ∈ nonunits
        (P.total.presheaf.stalk c) := by
      rw [← IsLocalRing.mem_maximalIdeal]
      exact hgerm_mem
    exact hnonunit hunit
  · intro y hyU hyZ
    rw [Scheme.zeroLocus_def] at hyZ
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, forall_eq] at hyZ
    have hnotunit : ¬ IsUnit ((P.total.presheaf.germ U0.1 y hyU).hom x) := by
      intro hu
      exact hyZ ((AlgebraicGeometry.Scheme.mem_basicOpen (X := P.total) (f := x) y hyU).mpr hu)
    have hstalk_y : I.stalkIdeal y =
        Ideal.span {(P.total.presheaf.germ U0.1 y hyU).hom x} := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_eq_map_germ I U0 hyU, hideal,
        Ideal.map_span, Set.image_singleton]
    have hne : I.stalkIdeal y ≠ ⊤ := by
      intro htop
      rw [hstalk_y, Ideal.span_singleton_eq_top] at htop
      exact hnotunit htop
    by_contra hyc
    exact hne (Scheme.Hom.stalkIdeal_ker_eq_top_of_notMem_range (P.marking i)
      (by rwa [hrange]))

end HodgeAtoms.Stack

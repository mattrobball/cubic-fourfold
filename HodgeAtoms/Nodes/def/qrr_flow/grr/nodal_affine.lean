module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import HodgeAtoms.Nodes.def.qrr_flow.grr.nodal_local
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalCapRegularFormula
import Mathlib.RingTheory.KrullDimension.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_syntomic_fitting_two_gen
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Node.Cotangent.Basic
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry IsLocalRing

namespace HodgeAtoms.Stack

/-- Over an affine base the reduced locus of nodes in a regular total space has
regular local rings, of dimension two less than the ambient local rings. -/
theorem qrrNodalAffine
    {R : Type} [CommRing R] {Z X : Scheme.{0}} [X.Over (Spec (.of R))]
    (hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R)))
    [TauCeti.AlgebraicGeometry.IsRegular X]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsReduced Z]
    (hsing : Set.range i =
      letI : LocallyOfFinitePresentation (X ↘ Spec (.of R)) :=
        hnodal.syntomic.locallyOfFinitePresentation
      ((X ↘ Spec (.of R)).smoothLocus : Set X)ᶜ)
    (z : Z) :
    IsRegularLocalRing (Z.presheaf.stalk z) ∧
    ringKrullDim (Z.presheaf.stalk z) + 2 = ringKrullDim (X.presheaf.stalk (i z)) := by
  classical
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hnodal.syntomic
  have hsupp_eq : (i.ker.support : Set X) = ((X.singularLocus R).support : Set X) := by
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq, hsing,
      Scheme.support_singularLocus_eq_compl_smoothLocus]
  -- Cover `X` by affine opens `V x` on which `X ↘ Spec R` is standard syntomic of rel dim 1.
  have hcover : ∀ x : X, ∃ (V : X.affineOpens) (_ : x ∈ V.val) (e : V.val ≤ (X ↘ Spec (.of R)) ⁻¹ᵁ ⊤),
      TauCeti.IsStandardSyntomicOfRelativeDimension 1 ((X ↘ Spec (.of R)).appLE ⊤ V e).hom :=
    fun x => SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension_appLE_top
      1 (X ↘ Spec (.of R)) x
  choose V hxV heV hsynV using hcover
  let x := i z
  let W : X.affineOpens := V x
  let A := Γ(X, W)
  let : Algebra R A := ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
  have hbase_eq : ((X.baseRingToStructurePresheaf R).app (op W.val)).hom =
      ((X ↘ Spec (.of R)).appLE ⊤ W (heV x)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  have hSynA : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R A := by
    rw [← TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap]
    change TauCeti.IsStandardSyntomicOfRelativeDimension 1
      ((X.baseRingToStructurePresheaf R).app (op W.val)).hom
    rw [hbase_eq]
    exact (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 1).2 _
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv (hsynV x)
  have : Algebra.FinitePresentation R A := hSynA.finitePresentation
  have : Algebra.FiniteType R A := inferInstance
  have : IsRegularRing A := TauCeti.AlgebraicGeometry.IsRegular.component_regular W
  let P₀ : Ideal A := i.ker.ideal W
  let J₀ : Ideal A := (X.singularLocus R).ideal W
  have hJ₀_eq : J₀ = TauCeti.fittingIdeal A Ω[A⁄R] 1 := Scheme.singularLocus_ideal R X W
  have hUnramA : Algebra.FormallyUnramified R (A ⧸ TauCeti.fittingIdeal A Ω[A⁄R] 1) := by
    rw [← hJ₀_eq]
    exact Scheme.formallyUnramified_quotient_singularLocus_ideal X hnodal W
  -- Step 1: `P₀` is radical because `Z` is reduced.
  have hP₀_rad : P₀.radical = P₀ := by
    apply le_antisymm _ Ideal.le_radical
    intro a ⟨n, hn⟩
    have hker : P₀ = RingHom.ker (i.app W.val).hom := Scheme.Hom.ker_apply i W
    rw [hker, RingHom.mem_ker] at hn ⊢
    rw [map_pow] at hn
    exact IsReduced.eq_zero _ ⟨n, hn⟩
  -- Step 2: `P₀` and `J₀` lie in the same primes of `A`, so `J₀.radical = P₀`.
  have hprime_iff : ∀ q : Ideal A, q.IsPrime → (P₀ ≤ q ↔ J₀ ≤ q) := by
    intro q hq
    let qSpec : PrimeSpectrum A := ⟨q, hq⟩
    let y : X := W.property.fromSpec qSpec
    have hyW : y ∈ W.val := by
      rw [← SetLike.mem_coe, ← W.property.range_fromSpec]
      exact Set.mem_range_self qSpec
    have hq_eq : (W.property.primeIdealOf ⟨y, hyW⟩).asIdeal = q :=
      congrArg PrimeSpectrum.asIdeal (W.property.primeIdealOf_fromSpec qSpec hyW)
    have hmem_iff (K : X.IdealSheafData) : y ∈ K.support ↔ K.ideal W ≤ q := by
      rw [K.mem_support_iff_of_mem hyW, Scheme.mem_zeroLocus_iff]
      constructor
      · intro h f hf
        rw [← hq_eq]
        exact not_not.mp ((W.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyW⟩ f).not.mp (h f hf))
      · intro h f hf
        have hfq : f ∈ (W.property.primeIdealOf ⟨y, hyW⟩).asIdeal := hq_eq.symm ▸ h hf
        exact (W.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyW⟩ f).not.mpr (not_not.mpr hfq)
    rw [← hmem_iff i.ker, ← hmem_iff (X.singularLocus R)]
    exact Set.ext_iff.mp hsupp_eq y
  have hJ₀_rad : J₀.radical = P₀ := by
    rw [← hP₀_rad, Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
    congr 1
    ext q
    exact ⟨fun ⟨hJ, hq⟩ => ⟨(hprime_iff q hq).mpr hJ, hq⟩,
      fun ⟨hP, hq⟩ => ⟨(hprime_iff q hq).mp hP, hq⟩⟩
  have hx : i z ∈ i.ker.support := by
    change i z ∈ (i.ker.support : Set X)
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.mem_range_self z
  have hxW : i z ∈ W.val := hxV x
  let q := (W.property.primeIdealOf ⟨i z, hxW⟩).asIdeal
  have : q.IsPrime := (W.property.primeIdealOf ⟨i z, hxW⟩).isPrime
  have hPq : P₀ ≤ q := by
    rw [i.ker.mem_support_iff_of_mem hxW, Scheme.mem_zeroLocus_iff] at hx
    exact fun f hf => not_not.mp
      ((W.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨i z,hxW⟩ f).not.mp (hx f hf))
  let Aq := Localization.AtPrime q
  have hJq : J₀ ≤ q := (hprime_iff q inferInstance).mp hPq
  have : IsRegularLocalRing Aq := IsRegularRing.isRegularLocalRing_localization q
  have : Algebra.EssFiniteType R Aq := Algebra.EssFiniteType.comp R A Aq
  have hfit_Aq : TauCeti.fittingIdeal Aq Ω[Aq⁄R] 1 = J₀.map (algebraMap A Aq) := by
    rw [hJ₀_eq]
    exact (KaehlerDifferential.isBaseChange_of_formallyEtale R A Aq).fittingIdeal_eq_map 1
  have hUnram_Aq : Algebra.FormallyUnramified R (Aq ⧸ TauCeti.fittingIdeal Aq Ω[Aq⁄R] 1) :=
    TauCeti.formallyUnramified_localization_quotient_fittingIdeal (K := R) (A := A) q.primeCompl
  have hspan_Aq : ∃ a b : Aq, TauCeti.fittingIdeal Aq Ω[Aq⁄R] 1 = Ideal.span {a, b} :=
    exists_span_pair_fittingIdeal_kaehlerDifferential_of_isStandardSyntomic hUnramA q
      (hJ₀_eq ▸ hJq)
  let P : Ideal Aq := P₀.map (algebraMap A Aq)
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    have hle : P ≤ maximalIdeal Aq := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hPq
    exact (maximalIdeal.isMaximal Aq).ne_top (top_le_iff.mp (htop ▸ hle))
  have hJ_rad : (TauCeti.fittingIdeal Aq Ω[Aq⁄R] 1).radical = P := by
    rw [hfit_Aq, ← IsLocalization.map_radical q.primeCompl Aq J₀, hJ₀_rad]
  let J := TauCeti.fittingIdeal Aq Ω[Aq⁄R] 1
  have hne : J ≠ ⊤ := fun e => hP_ne_top
    (top_le_iff.mp (e ▸ (show J ≤ P from hJ_rad ▸ Ideal.le_radical)))
  obtain ⟨hreg, hdim⟩ := qrrNodalLocal J rfl hne hUnram_Aq hspan_Aq
  have hprime : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  have heq : J = P := hprime.radical.symm.trans hJ_rad
  rw [heq] at hreg hdim
  let D := X.presheaf.stalk (i z)
  let : Algebra A D := (X.presheaf.germ W.val (i z) hxW).hom.toAlgebra
  have : IsLocalization.AtPrime D q := W.property.isLocalization_stalk ⟨i z, hxW⟩
  let e : D ≃ₐ[A] Aq := IsLocalization.algEquiv q.primeCompl D Aq
  have hk : P = (RingHom.ker (i.stalkMap z).hom).map e.toRingEquiv.toRingHom := by
    rw [← Stacks.Chow.stalkIdeal_ker_eq_ker_stalkMap i z hx,
      Stacks.AlgebraicGeometry.stalkIdeal_eq_map_germ _ _ _ W.property hxW, Ideal.map_map]
    unfold P
    congr 1
    ext a
    exact (e.commutes a).symm
  let eqv := (RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap z).hom)
    (i.stalkMap_surjective z)).symm.trans (Ideal.quotientEquiv _ _ e.toRingEquiv hk)
  exact ⟨IsRegularLocalRing.of_ringEquiv eqv.symm, by
    rw [ringKrullDim_eq_of_ringEquiv eqv, hdim]
    exact ringKrullDim_eq_of_ringEquiv e.toRingEquiv.symm⟩

end HodgeAtoms.Stack

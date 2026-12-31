module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.DisjointSections
public import TauCeti.AlgebraicGeometry.Curves.Basic
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.NormalCrossingsResolution
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChainDominating
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.FactorizationBirationalMapsUnconditional
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.PointBlowupChainRegularity
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupFactorizationStep
import StacksFrontier.AlgebraicGeometry.F6Rank136.ExceptionalCurveContractionClassifying
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteTypePoint
import StacksFrontier.AlgebraicGeometry.Models.RegularProperModelExists
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CurveResolution
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Scheme.Snc.Defs
import Hironaka.Algebra.Local.RegularSystem
import Hironaka.Scheme.Snc.HasSncWith
import Hironaka.Scheme.Snc.Coordinates
import Hironaka.Scheme.Snc.Dictionary
import Hironaka.Scheme.Snc.DictionaryOrder
import Hironaka.Scheme.Smooth.SubschemeStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.Formula
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenary
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenaryExamples
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Japanese
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ClosedPointResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.NormalizationCriterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.scheme_isomorphism_locus
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import StacksFrontier.Examples.Stacks.NonAlgebraicHomStack.PartAGeometry
import HodgeConjecture.Mathlib.Topology.KrullDimension

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

private theorem isRegularLocalRing_stalk_of_isSncDivisor {X : Scheme.{u}} [IsNoetherian X]
    {Z : Set X} (hZ : Scheme.IsSncDivisor Z) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  classical
  obtain ⟨F, hF, -⟩ := hZ
  obtain ⟨n, z, hz, -⟩ := hF.2 x
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hfg : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).FG :=
    ⟨Finset.image z Finset.univ, by simpa using hz.1⟩
  have hle : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank ≤ n :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg n).mpr ⟨z, hz.1⟩
  rw [← hz.2]
  exact_mod_cast hle

private theorem isSncDivisor_support_of_isStrictNormalCrossingsDivisor {X : Scheme.{u}}
    [IsNoetherian X] (hXreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (D : X.IdealSheafData) (hD : Stacks.Divisors.IsStrictNormalCrossingsDivisor D) :
    Scheme.IsSncDivisor (D.support : Set X) := by
  classical
  set E : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal D.support with hEdef
  have hDred : AlgebraicGeometry.IsReduced D.subscheme :=
    ((Stacks.Divisors.isStrictNormalCrossingsDivisor_iff D hD.1).mp hD).1
  have hED : E = D :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq E D
      (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _)
      hDred (by rw [hEdef, Scheme.IdealSheafData.support_vanishingIdeal])
  have hboundary : E.IsSncBoundary := by
    intro x _
    by_cases hx : x ∈ (D.support : Set X)
    · obtain ⟨y, hy⟩ : ∃ y : D.subscheme, D.subschemeι.base y = x := by
        have hx' : x ∈ Set.range D.subschemeι.base := by
          rwa [Scheme.IdealSheafData.range_subschemeι]
        exact hx'
      subst hy
      obtain ⟨hregR, rs, r, hrsys, hofList, -, -, hker⟩ := hD.2 y
      haveI : IsRegularLocalRing (X.presheaf.stalk (D.subschemeι.base y)) := hregR
      have hzspan : Ideal.span (Set.range (fun i : Fin rs.length => rs.get i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk (D.subschemeι.base y)) := by
        rw [← hofList, Ideal.ofList]
        congr 1
        ext a
        simp [List.mem_iff_get]
      have hzcard : ((rs.length : WithBot ℕ∞)) =
          ringKrullDim (X.presheaf.stalk (D.subschemeι.base y)) := hrsys.2.symm
      have hnotmem : ∀ i : Fin rs.length, rs.get i ∉
          (IsLocalRing.maximalIdeal (X.presheaf.stalk (D.subschemeι.base y)))^2 :=
        fun i => IsLocalRing.notMem_sq_of_span_eq _ hzspan.symm hzcard i
      have hmem : ∀ i : Fin rs.length, rs.get i ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk (D.subschemeι.base y)) :=
        fun i => hzspan ▸ Ideal.subset_span ⟨i, rfl⟩
      have hne : ∀ i : Fin rs.length, rs.get i ≠ 0 :=
        fun i h0 => hnotmem i (h0.symm ▸ Ideal.zero_mem _)
      have hirr : ∀ i : Fin rs.length, Irreducible (rs.get i) := by
        intro i
        refine ⟨fun hu => (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp (hmem i))) hu, ?_⟩
        intro b c hbc
        by_contra hcon
        push_neg at hcon
        have hb : b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (D.subschemeι.base y)) :=
          (IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hcon.1)
        have hc : c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (D.subschemeι.base y)) :=
          (IsLocalRing.mem_maximalIdeal c).mpr (mem_nonunits_iff.mpr hcon.2)
        exact hnotmem i (by rw [pow_two, hbc]; exact Ideal.mul_mem_mul hb hc)
      have hprime : ∀ i : Fin rs.length, Prime (rs.get i) :=
        fun i => UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr i)
      have hspanprime : ∀ i : Fin rs.length, (Ideal.span {rs.get i}).IsPrime :=
        fun i => (Ideal.span_singleton_prime (hne i)).mpr (hprime i)
      have hDstalk : D.stalkIdeal (D.subschemeι.base y) =
          Ideal.span {(rs.take r).prod} :=
        (AlgebraicGeometry.Scheme.IdealSheafData.ker_stalkMap_subschemeι D y).symm.trans
          hker
      refine ⟨rs.length, fun i => rs.get i, ⟨hzspan, hzcard⟩, ?_, ∅, ?_⟩
      · intro P hP
        rw [hED, hDstalk] at hP
        have hprodmem : (rs.take r).prod ∈ P :=
          hP.1.2 (Ideal.mem_span_singleton_self _)
        have key : ∀ l : List (X.presheaf.stalk (D.subschemeι.base y)), l.prod ∈ P →
            ∃ a ∈ l, a ∈ P := by
          intro l
          induction l with
          | nil =>
            intro h
            simp only [List.prod_nil] at h
            exact absurd (Ideal.eq_top_of_isUnit_mem P h isUnit_one) hP.1.1.ne_top
          | cons a l ih =>
            intro h
            rw [List.prod_cons] at h
            rcases (hP.1.1.mem_or_mem h) with ha | ha
            · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩
            · obtain ⟨b, hb, hbP⟩ := ih ha
              exact ⟨b, List.mem_cons.mpr (Or.inr hb), hbP⟩
        obtain ⟨a, ha_mem, haP⟩ := key _ hprodmem
        obtain ⟨i, hi⟩ : ∃ i : Fin rs.length, rs.get i = a :=
          List.mem_iff_get.mp (List.mem_of_mem_take ha_mem)
        have hQle : Ideal.span {a} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haP)
        have hleQ : Ideal.span {(rs.take r).prod} ≤ Ideal.span {a} :=
          Ideal.span_singleton_le_span_singleton.mpr (List.dvd_prod ha_mem)
        have hPQ : Ideal.span {a} = P :=
          le_antisymm hQle (hP.2 ⟨hi.symm ▸ hspanprime i, hleQ⟩ hQle)
        refine ⟨i, ?_⟩
        show P = Ideal.span {rs.get i}
        rw [hi]
        exact hPQ.symm
      · simp [Scheme.IdealSheafData.stalkIdeal_bot]
    · haveI : IsRegularLocalRing (X.presheaf.stalk x) := hXreg x
      obtain ⟨n, z, hspan, hdim⟩ :=
        AlgebraicGeometry.exists_fin_span_eq_maximalIdeal (X.presheaf.stalk x)
      refine ⟨n, z, ⟨hspan, hdim⟩, ?_, ∅, ?_⟩
      · intro P hP
        have htop : E.stalkIdeal x = ⊤ := by
          apply Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support
          rw [hEdef, Scheme.IdealSheafData.support_vanishingIdeal]
          exact hx
        rw [htop] at hP
        exact absurd (eq_top_iff.mpr hP.1.2) hP.1.1.ne_top
      · simp [Scheme.IdealSheafData.stalkIdeal_bot]
  refine ⟨E.componentFamily, ?_, ?_⟩
  · refine ⟨fun η => ?_, fun x => ?_⟩
    · apply AlgebraicGeometry.isRegular_subscheme_of_isRegularLocalRing_quotient
      intro w hw
      obtain ⟨n, z, hrs, hmin, -, -⟩ :=
        hboundary w (by rw [Scheme.IdealSheafData.support_bot]; trivial)
      have hwη : η.1 ⤳ w := by
        change w ∈ (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure {η.1})).support at hw
        rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
        exact specializes_iff_mem_closure.mpr hw
      obtain ⟨i, hi⟩ := hmin _
        (Hironaka.Sequence.stalkIdeal_vanishingIdeal_mem_minimalPrimes E η.2 hwη)
      haveI : IsRegularLocalRing (X.presheaf.stalk w) := hXreg w
      refine AlgebraicGeometry.isRegularLocalRing_quotient_stalkIdeal_of_eq_span hrs (s := {i}) ?_
      change (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure {η.1})).stalkIdeal w = _
      rw [hi]
      simp
    · obtain ⟨n, z, hrs, hmin, -, -⟩ :=
        hboundary x (by rw [Scheme.IdealSheafData.support_bot]; trivial)
      exact ⟨n, z, (Hironaka.Sequence.componentFamily_isSncAt_iff E x z).mpr ⟨hrs, hmin⟩⟩
  · rw [AlgebraicGeometry.support_componentFamily, hEdef,
      Scheme.IdealSheafData.support_vanishingIdeal]

private theorem exists_model_hom_of_proper_birational {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (M : TauCeti.Model R K C toK) [M.IsProper]
    (hMreg : ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x))
    (hCint : IsIntegral C) (hCdim : topologicalKrullDim C ≤ 1)
    {W : Scheme.{u}} [IsNoetherian W]
    (hWreg : ∀ x : W, IsRegularLocalRing (W.presheaf.stalk x)) (hWint : IsIntegral W)
    (φ : W ⟶ M.total) [IsProper φ] (hflat : Flat (φ ≫ M.toBase))
    (hbir : Stacks.AlgebraicGeometry.IsBirational φ) :
    ∃ (N : TauCeti.Model R K C toK) (_ : N.IsProper) (f : N ⟶ M) (hNtot : N.total = W),
      f.hom = eqToHom hNtot ≫ φ ∧ N.toBase = eqToHom hNtot ≫ φ ≫ M.toBase := by
  classical
  haveI : C.Over (Spec (.of K)) := ⟨toK⟩
  haveI : IsNoetherian M.total := M.isNoetherian_total
  haveI : IrreducibleSpace W := by haveI := hWint; infer_instance
  haveI : IrreducibleSpace C := by haveI := hCint; infer_instance
  haveI : IsOpenImmersion (TauCeti.genericFiberι R K (φ ≫ M.toBase)) :=
    TauCeti.isOpenImmersion_genericFiberι R K _
  haveI : IsOpenImmersion (TauCeti.genericFiberι R K M.toBase) :=
    TauCeti.isOpenImmersion_genericFiberι R K _
  haveI : IsOpenImmersion M.genericι := M.isOpenImmersion_genericι
  haveI : ∀ x : M.total, IsDomain (M.total.presheaf.stalk x) := fun x => by
    haveI := hMreg x
    exact TauCeti.IsRegularLocalRing.isDomain
  haveI : ∀ x : M.total, UniqueFactorizationMonoid (M.total.presheaf.stalk x) := fun x => by
    haveI := hMreg x
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme M.total :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  haveI : ∀ x : W, IsDomain (W.presheaf.stalk x) := fun x => by
    haveI := hWreg x
    exact TauCeti.IsRegularLocalRing.isDomain
  haveI : ∀ x : W, UniqueFactorizationMonoid (W.presheaf.stalk x) := fun x => by
    haveI := hWreg x
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme W :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme
      (TauCeti.genericFiber R K M.toBase).left :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
      (TauCeti.genericFiberι R K M.toBase)
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme
      (TauCeti.genericFiber R K (φ ≫ M.toBase)).left :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
      (TauCeti.genericFiberι R K (φ ≫ M.toBase))
  have hCreg : ∀ y : C, IsRegularLocalRing (C.presheaf.stalk y) := by
    intro y
    haveI : IsRegularLocalRing (M.total.presheaf.stalk (M.genericι y)) := hMreg _
    exact IsRegularLocalRing.of_ringEquiv
      (CategoryTheory.Iso.commRingCatIsoToRingEquiv (asIso (M.genericι.stalkMap y)))
  haveI : IsIntegral M.total := by
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    have hdense : Dense (Set.range M.genericι.base) := by
      haveI : IsDominant M.genericι := inferInstance
      exact M.genericι.denseRange
    have h1 : IsIrreducible (Set.range M.genericι.base) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ C).image _ M.genericι.continuous.continuousOn
    have hpre : IsPreirreducible (Set.univ : Set M.total) := by
      have h := h1.closure.isPreirreducible
      rwa [hdense.closure_eq] at h
    exact ⟨{ toPreirreducibleSpace := ⟨hpre⟩, toNonempty := ⟨M.genericι (genericPoint C)⟩ },
      inferInstance⟩
  haveI : IrreducibleSpace M.total := inferInstance
  have hbaseM : M.toBase.base (genericPoint M.total) = genericPoint (Spec (.of R)) := by
    have hηMrange : genericPoint M.total ∈ Set.range M.genericι.base := by
      rw [(genericPoint_spec (α := M.total)).mem_open_set_iff
        M.isOpenImmersion_genericι.isOpen_range]
      exact ⟨M.genericι (genericPoint C), Set.mem_univ _, ⟨genericPoint C, rfl⟩⟩
    obtain ⟨c, hc⟩ := hηMrange
    rw [← hc]
    have h1 : (M.genericι ≫ M.toBase).base c = genericPoint (Spec (.of R)) := by
      rw [M.genericι_toBase]
      simp only [Scheme.Hom.comp_apply]
      have hK : toK.base c = genericPoint (Spec (.of K)) := Subsingleton.elim _ _
      rw [hK]
      have hgenK : IsGenericPoint (⟨⊥, inferInstance⟩ : Spec (.of K)) Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro q
        exact ⟨fun _ => Set.mem_univ q, fun _ => (PrimeSpectrum.le_iff_specializes _ _).mp bot_le⟩
      have hgenR : IsGenericPoint (⟨⊥, inferInstance⟩ : Spec (.of R)) Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro q
        exact ⟨fun _ => Set.mem_univ q, fun _ => (PrimeSpectrum.le_iff_specializes _ _).mp bot_le⟩
      have hEqK : genericPoint (Spec (.of K)) = ⟨⊥, inferInstance⟩ :=
        (genericPoint_spec (α := Spec (.of K))).eq hgenK
      have hEqR : genericPoint (Spec (.of R)) = ⟨⊥, inferInstance⟩ :=
        (genericPoint_spec (α := Spec (.of R))).eq hgenR
      rw [hEqK, hEqR]
      show (⟨(⊥ : Ideal K).comap (algebraMap R K), inferInstance⟩ : Spec (.of R)) =
        ⟨⊥, inferInstance⟩
      simp only [PrimeSpectrum.mk.injEq]
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_comap] at hx
      simp only [Ideal.mem_bot] at hx ⊢
      exact (IsFractionRing.injective R K).eq_iff.mp (by rw [hx]; simp)
    exact h1
  have hηW : φ.base (genericPoint W) = genericPoint M.total := by
    have hmem : φ.base (genericPoint W) ∈ genericPoints M.total := by
      apply hbir.bijOn.mapsTo
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton (genericPoint W)
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hmem
  have hbaseW : (φ ≫ M.toBase).base (genericPoint W) = genericPoint (Spec (.of R)) := by
    simp only [Scheme.Hom.comp_apply]
    rw [hηW, hbaseM]
  haveI : IrreducibleSpace (TauCeti.genericFiber R K (φ ≫ M.toBase)).left := by
    obtain ⟨ptWK, hptWK⟩ : ∃ x, (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base x =
        genericPoint W := by
      have hmem : genericPoint W ∈ Set.range (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base := by
        rw [TauCeti.range_genericFiberι]
        exact hbaseW
      exact hmem
    have hpre : IsPreirreducible (Set.univ :
        Set (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) := by
      have h2 := (IrreducibleSpace.isIrreducible_univ W).isPreirreducible.preimage
        (f := (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base)
        (Scheme.Hom.isOpenEmbedding _)
      rwa [Set.preimage_univ] at h2
    exact { toPreirreducibleSpace := ⟨hpre⟩, toNonempty := ⟨ptWK⟩ }
  haveI : IrreducibleSpace (TauCeti.genericFiber R K M.toBase).left := by
    obtain ⟨ptCK, hptCK⟩ : ∃ x, (TauCeti.genericFiberι R K M.toBase).base x =
        genericPoint M.total := by
      have hmem : genericPoint M.total ∈ Set.range (TauCeti.genericFiberι R K M.toBase).base := by
        rw [TauCeti.range_genericFiberι]
        exact hbaseM
      exact hmem
    have hpre : IsPreirreducible (Set.univ :
        Set (TauCeti.genericFiber R K M.toBase).left) := by
      have h2 := (IrreducibleSpace.isIrreducible_univ M.total).isPreirreducible.preimage
        (f := (TauCeti.genericFiberι R K M.toBase).base)
        (Scheme.Hom.isOpenEmbedding _)
      rwa [Set.preimage_univ] at h2
    exact { toPreirreducibleSpace := ⟨hpre⟩, toNonempty := ⟨ptCK⟩ }
  haveI : IsIntegral (TauCeti.genericFiber R K (φ ≫ M.toBase)).left := by
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral (TauCeti.genericFiber R K M.toBase).left := by
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨inferInstance, inferInstance⟩
  set φK := TauCeti.genericFiberMapOfHom R K φ (rfl : φ ≫ M.toBase = φ ≫ M.toBase) with hφKdef
  have hgenW : IsGenericPoint (TauCeti.genericFiberι R K (φ ≫ M.toBase)
      (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) Set.univ := by
    haveI : AlgebraicGeometry.IsSchemeTheoreticallyDominant
        (TauCeti.genericFiberι R K (φ ≫ M.toBase)) :=
      TauCeti.isSchemeTheoreticallyDominant_genericFiberι R K
        (IsFractionRing.injective R K) (φ ≫ M.toBase)
    have hdense : Dense (Set.range (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base) := by
      haveI : IsDominant (TauCeti.genericFiberι R K (φ ≫ M.toBase)) := inferInstance
      exact (TauCeti.genericFiberι R K (φ ≫ M.toBase)).denseRange
    rw [isGenericPoint_def]
    apply Set.eq_univ_of_forall
    intro z
    have hmem : ∀ w ∈ Set.range (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base,
        w ∈ closure {TauCeti.genericFiberι R K (φ ≫ M.toBase) (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)} := by
      intro w hw
      obtain ⟨w', hw'⟩ := hw
      have h1 : w' ∈ closure ({genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left} :
          Set (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) :=
        (genericPoint_specializes w').mem_closure
      have h2 := image_closure_subset_closure_image
        (TauCeti.genericFiberι R K (φ ≫ M.toBase)).continuous
        (s := {genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left})
        ⟨w', h1, rfl⟩
      rw [Set.image_singleton] at h2
      exact hw' ▸ h2
    have hzmem : z ∈ closure (Set.range (TauCeti.genericFiberι R K (φ ≫ M.toBase)).base) := by
      rw [hdense.closure_eq]
      exact Set.mem_univ z
    have hz2 := closure_mono hmem hzmem
    rwa [closure_closure] at hz2
  have hηWK : TauCeti.genericFiberι R K (φ ≫ M.toBase)
      (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) = genericPoint W :=
    hgenW.eq (genericPoint_spec _)
  have hgenCK : IsGenericPoint (TauCeti.genericFiberι R K M.toBase
      (genericPoint (TauCeti.genericFiber R K M.toBase).left)) Set.univ := by
    haveI : AlgebraicGeometry.IsSchemeTheoreticallyDominant
        (TauCeti.genericFiberι R K M.toBase) :=
      TauCeti.isSchemeTheoreticallyDominant_genericFiberι R K
        (IsFractionRing.injective R K) M.toBase
    have hdense : Dense (Set.range (TauCeti.genericFiberι R K M.toBase).base) := by
      haveI : IsDominant (TauCeti.genericFiberι R K M.toBase) := inferInstance
      exact (TauCeti.genericFiberι R K M.toBase).denseRange
    rw [isGenericPoint_def]
    apply Set.eq_univ_of_forall
    intro z
    have hmem : ∀ w ∈ Set.range (TauCeti.genericFiberι R K M.toBase).base,
        w ∈ closure {TauCeti.genericFiberι R K M.toBase (genericPoint (TauCeti.genericFiber R K M.toBase).left)} := by
      intro w hw
      obtain ⟨w', hw'⟩ := hw
      have h1 : w' ∈ closure ({genericPoint (TauCeti.genericFiber R K M.toBase).left} :
          Set (TauCeti.genericFiber R K M.toBase).left) :=
        (genericPoint_specializes w').mem_closure
      have h2 := image_closure_subset_closure_image
        (TauCeti.genericFiberι R K M.toBase).continuous
        (s := {genericPoint (TauCeti.genericFiber R K M.toBase).left})
        ⟨w', h1, rfl⟩
      rw [Set.image_singleton] at h2
      exact hw' ▸ h2
    have hzmem : z ∈ closure (Set.range (TauCeti.genericFiberι R K M.toBase).base) := by
      rw [hdense.closure_eq]
      exact Set.mem_univ z
    have hz2 := closure_mono hmem hzmem
    rwa [closure_closure] at hz2
  have hηCK : TauCeti.genericFiberι R K M.toBase
      (genericPoint (TauCeti.genericFiber R K M.toBase).left) = genericPoint M.total :=
    hgenCK.eq (genericPoint_spec _)
  have hφKη : φK.base (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) =
      genericPoint (TauCeti.genericFiber R K M.toBase).left := by
    have hinj : Function.Injective (TauCeti.genericFiberι R K M.toBase).base :=
      (Scheme.Hom.isOpenEmbedding (TauCeti.genericFiberι R K M.toBase)).isEmbedding.injective
    have hcomp : (φK ≫ TauCeti.genericFiberι R K M.toBase).base
        (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) =
        (TauCeti.genericFiberι R K (φ ≫ M.toBase) ≫ φ).base
          (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left) := by
      rw [hφKdef, TauCeti.genericFiberMapOfHom_genericFiberι]
    simp only [Scheme.Hom.comp_apply] at hcomp
    apply hinj
    show (TauCeti.genericFiberι R K M.toBase).base (φK.base
      (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) =
      (TauCeti.genericFiberι R K M.toBase).base
        (genericPoint (TauCeti.genericFiber R K M.toBase).left)
    rw [hcomp, hηWK, hηW, ← hηCK]
  have hbirK : Stacks.AlgebraicGeometry.IsBirational φK := by
    rw [Stacks.AlgebraicGeometry.isBirational_iff]
    constructor
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      refine ⟨fun x hx => ?_, fun x hx y hy _ => by
        rw [Set.mem_singleton_iff] at hx hy
        rw [hx, hy], fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx ⊢
        rw [hx, hφKη]
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left,
          Set.mem_singleton _, by rw [hφKη, hx]⟩
    · intro x hx
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      haveI : IsIso ((TauCeti.genericFiberι R K (φ ≫ M.toBase)).stalkMap
          (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) := inferInstance
      haveI : IsIso (φ.stalkMap (genericPoint W)) := by
        apply hbir.isIso_stalkMap
        rw [genericPoints_eq_singleton]
        exact Set.mem_singleton _
      have hmor : φK ≫ TauCeti.genericFiberι R K M.toBase =
          TauCeti.genericFiberι R K (φ ≫ M.toBase) ≫ φ :=
        TauCeti.genericFiberMapOfHom_genericFiberι R K φ _
      haveI hφstalk : IsIso (φ.stalkMap (TauCeti.genericFiberι R K (φ ≫ M.toBase)
          (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left))) :=
        hηWK ▸ (inferInstance : IsIso (φ.stalkMap (genericPoint W)))
      haveI : IsIso ((TauCeti.genericFiberι R K (φ ≫ M.toBase) ≫ φ).stalkMap
          (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) := by
        rw [Scheme.Hom.stalkMap_comp]
        exact @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ hφstalk inferInstance
      haveI hcompIso : IsIso ((φK ≫ TauCeti.genericFiberι R K M.toBase).stalkMap
          (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) := by
        rw [hmor]
        infer_instance
      rw [Scheme.Hom.stalkMap_comp] at hcompIso
      haveI hcompIso2 : IsIso ((TauCeti.genericFiberι R K M.toBase).stalkMap
            (φK (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) ≫
          φK.stalkMap (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left)) :=
        hcompIso
      haveI : IsIso ((TauCeti.genericFiberι R K M.toBase).stalkMap
          (φK (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left))) :=
        inferInstance
      exact CategoryTheory.IsIso.of_isIso_comp_left
        ((TauCeti.genericFiberι R K M.toBase).stalkMap
          (φK (genericPoint (TauCeti.genericFiber R K (φ ≫ M.toBase)).left))) _
  haveI : IsProper φK := by
    have h1 : IsPullback φK (TauCeti.genericFiberι R K (φ ≫ M.toBase))
        (TauCeti.genericFiberι R K M.toBase) φ := by
      rw [hφKdef]
      exact TauCeti.isPullback_genericFiberMapOfHom R K φ _
    exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsProper) h1.flip inferInstance
  have hφKiso : IsIso φK := by
    haveI : IsLocallyNoetherian (TauCeti.genericFiber R K M.toBase).left :=
      AlgebraicGeometry.isLocallyNoetherian_of_isOpenImmersion
        (TauCeti.genericFiberι R K M.toBase)
    haveI : IsNoetherian (TauCeti.genericFiber R K M.toBase).left := by
      rw [AlgebraicGeometry.isNoetherian_iff]
      refine ⟨inferInstance, ?_⟩
      haveI : QuasiCompact (TauCeti.genericFiberι R K M.toBase) := inferInstance
      exact inferInstanceAs (CompactSpace
        (pullback M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u}))
    have hfin : IsFinite φK := by
      apply Stacks.AlgebraicGeometry.isFinite_of_isProper_of_isBirational φK hbirK
      have hih : ∀ y : (TauCeti.genericFiber R K M.toBase).left,
          ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.base
            (((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.base y) = y := by
        intro y
        have h2 : (((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom ≫
            ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv).base y = y := by
          rw [CategoryTheory.Iso.hom_inv_id]
          rfl
        simpa [Scheme.Hom.comp_apply] using h2
      have hhi : ∀ x : C,
          ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.base
            (((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.base x) = x := by
        intro x
        have h2 : (((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv ≫
            ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom).base x = x := by
          rw [CategoryTheory.Iso.inv_hom_id]
          rfl
        simpa [Scheme.Hom.comp_apply] using h2
      have hhomeo : IsHomeomorph
          ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.base := by
        refine ⟨((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.continuous, ?_,
          ⟨?_, ?_⟩⟩
        · intro U hU
          have himg : ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.base '' U =
              ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.base ⁻¹' U := by
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩
              show ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.base
                (((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).hom.base x) ∈ U
              rw [hih]
              exact hx
            · intro hy
              exact ⟨_, hy, hhi y⟩
          rw [himg]
          exact (continuous_def.mp
            ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.continuous) U hU
        · intro x y h
          have h2 := congrArg
            ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).inv.base h
          simp only [hih] at h2
          exact h2
        · intro x
          exact ⟨_, hhi x⟩
      have hdim : topologicalKrullDim (TauCeti.genericFiber R K M.toBase).left =
          topologicalKrullDim C :=
        IsHomeomorph.topologicalKrullDim_eq _ hhomeo
      rw [hdim]
      exact hCdim
    haveI : IsFinite φK := hfin
    apply Stacks.AlgebraicGeometry.isIso_of_isBirational_of_forall_isNormal_quasiFiniteAt φK hbirK
    intro y
    right
    constructor
    · intro p _
      haveI : IsDomain ((TauCeti.genericFiber R K M.toBase).left.presheaf.stalk y) :=
        TauCeti.AlgebraicGeometry.IsNormalScheme.isDomain_stalk y
      haveI : IsIntegrallyClosed ((TauCeti.genericFiber R K M.toBase).left.presheaf.stalk y) :=
        TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_stalk y
      refine ⟨inferInstance, ?_⟩
      exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p)
        p.primeCompl (fun x hx => mem_nonZeroDivisors_of_ne_zero
          (fun hx0 => (Ideal.mem_primeCompl_iff.mp hx) (hx0.symm ▸ Ideal.zero_mem p)))
    · have hsurj : Function.Surjective φK.base := by
        have hclosed : IsClosed (Set.range φK.base) := by
          rw [← Set.image_univ]
          exact φK.isClosedMap Set.univ isClosed_univ
        have hdense : Dense (Set.range φK.base) := by
          rw [dense_iff_closure_eq]
          apply Set.eq_univ_of_forall
          intro z
          have hz : z ∈ closure ({genericPoint (TauCeti.genericFiber R K M.toBase).left} :
              Set (TauCeti.genericFiber R K M.toBase).left) :=
            (genericPoint_specializes z).mem_closure
          have hηmem : genericPoint (TauCeti.genericFiber R K M.toBase).left ∈
              Set.range φK.base := ⟨_, hφKη⟩
          exact closure_mono (Set.singleton_subset_iff.mpr hηmem) hz
        have hrange : Set.range φK.base = Set.univ := by
          rw [← hclosed.closure_eq, hdense.closure_eq]
        intro z
        have hz2 : z ∈ Set.range φK.base := by rw [hrange]; exact Set.mem_univ z
        exact hz2
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨x, hx, ⟨Stacks.AlgebraicGeometry.finiteTypeAt_of_locallyOfFiniteType φK x, ?_⟩⟩
      show (φK.stalkMap x).hom.QuasiFinite
      haveI : LocallyQuasiFinite φK := inferInstance
      exact Scheme.Hom.quasiFiniteAt φK x
  have hjφ : (M.genericFiberIso.inv.left ≫ inv φK ≫
        TauCeti.genericFiberι R K (φ ≫ M.toBase)) ≫ φ = M.genericι := by
    calc (M.genericFiberIso.inv.left ≫ inv φK ≫
          TauCeti.genericFiberι R K (φ ≫ M.toBase)) ≫ φ
        = M.genericFiberIso.inv.left ≫ inv φK ≫
            (TauCeti.genericFiberι R K (φ ≫ M.toBase) ≫ φ) := by
          simp only [Category.assoc]
      _ = M.genericFiberIso.inv.left ≫ inv φK ≫
            (φK ≫ TauCeti.genericFiberι R K M.toBase) := by
          rw [TauCeti.genericFiberMapOfHom_genericFiberι]
      _ = M.genericFiberIso.inv.left ≫ TauCeti.genericFiberι R K M.toBase := by
          simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = M.genericι := (TauCeti.Model.genericι_def M).symm
  have hpb : IsPullback (M.genericFiberIso.inv.left ≫ inv φK ≫
        TauCeti.genericFiberι R K (φ ≫ M.toBase)) toK (φ ≫ M.toBase)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    apply IsPullback.of_iso_pullback (CommSq.mk (by
      calc (M.genericFiberIso.inv.left ≫ inv φK ≫
            TauCeti.genericFiberι R K (φ ≫ M.toBase)) ≫ (φ ≫ M.toBase)
          = ((M.genericFiberIso.inv.left ≫ inv φK ≫
              TauCeti.genericFiberι R K (φ ≫ M.toBase)) ≫ φ) ≫ M.toBase :=
            (Category.assoc _ _ _).symm
        _ = M.genericι ≫ M.toBase := by rw [hjφ]
        _ = toK ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := M.genericι_toBase))
      ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso.symm ≪≫ (asIso φK).symm)
    · simp
    · show M.genericFiberIso.inv.left ≫ inv φK ≫
          pullback.snd (φ ≫ M.toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) = toK
      calc M.genericFiberIso.inv.left ≫ inv φK ≫
            pullback.snd (φ ≫ M.toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K)))
          = M.genericFiberIso.inv.left ≫
              pullback.snd M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
            have hsnd : pullback.snd (φ ≫ M.toBase)
                (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
                φK ≫ pullback.snd M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
              (TauCeti.genericFiberMapOfHom_snd R K φ
                (rfl : φ ≫ M.toBase = φ ≫ M.toBase)).symm
            rw [hsnd,
              ← Category.assoc (inv φK) φK
                (pullback.snd M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
            simp only [CategoryTheory.IsIso.inv_hom_id, Category.id_comp]
        _ = toK := Over.w M.genericFiberIso.inv
  haveI : Flat (φ ≫ M.toBase) := hflat
  haveI : LocallyOfFinitePresentation (φ ≫ M.toBase) := by infer_instance
  haveI : QuasiCompact (φ ≫ M.toBase) := by infer_instance
  haveI : QuasiSeparated (φ ≫ M.toBase) := by infer_instance
  haveI : IsProper (φ ≫ M.toBase) := inferInstance
  refine ⟨TauCeti.Model.ofIsPullback (φ ≫ M.toBase) hpb,
    by
      show AlgebraicGeometry.IsProper (TauCeti.Model.ofIsPullback (φ ≫ M.toBase) hpb).toBase
      rw [TauCeti.Model.ofIsPullback_toBase]
      infer_instance,
    ⟨φ, rfl, ?_⟩, rfl, (Category.id_comp φ).symm, (Category.id_comp (φ ≫ M.toBase)).symm⟩
  apply TauCeti.Model.genericFiberMapOfHom_genericFiberIso_hom_left
  simp only [TauCeti.Model.genericι_ofIsPullback, eqToHom_refl, CategoryTheory.eqToHom_trans,
    Category.id_comp]
  exact hjφ

private theorem exists_hom_of_hom_comp {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {A B M : TauCeti.Model R K C toK}
    (f : A ⟶ M) (g : B ⟶ M) (φ : A.total ⟶ B.total) (hφ : φ ≫ g.hom = f.hom) :
    ∃ h : A ⟶ B, h.hom = φ := by
  have hbase : φ ≫ B.toBase = A.toBase := by
    calc φ ≫ B.toBase = φ ≫ (g.hom ≫ M.toBase) := by rw [g.overBase]
      _ = (φ ≫ g.hom) ≫ M.toBase := (Category.assoc _ _ _).symm
      _ = f.hom ≫ M.toBase := by rw [hφ]
      _ = A.toBase := f.overBase
  have hgen : TauCeti.genericFiberMapOfHom R K φ hbase ≫ B.genericFiberIso.hom.left =
      A.genericFiberIso.hom.left := by
    rw [← g.genericFiber, ← Category.assoc, ← TauCeti.genericFiberMapOfHom_comp]
    simp only [hφ]
    exact f.genericFiber
  have hι : A.genericι ≫ φ = B.genericι := by
    calc A.genericι ≫ φ
        = A.genericFiberIso.inv.left ≫ TauCeti.genericFiberι R K A.toBase ≫ φ := by
          rw [TauCeti.Model.genericι_def, Category.assoc]
      _ = A.genericFiberIso.inv.left ≫
            (TauCeti.genericFiberMapOfHom R K φ hbase ≫ TauCeti.genericFiberι R K B.toBase) := by
          rw [← TauCeti.genericFiberMapOfHom_genericFiberι]
      _ = A.genericFiberIso.inv.left ≫ (TauCeti.genericFiberMapOfHom R K φ hbase ≫
            B.genericFiberIso.hom.left ≫ B.genericι) := by
          rw [← TauCeti.Model.genericFiberIso_hom_left_genericι]
      _ = A.genericFiberIso.inv.left ≫ (A.genericFiberIso.hom.left ≫ B.genericι) := by
          congr 1
          rw [← Category.assoc, hgen]
      _ = B.genericι := by simp [Category.assoc]
  exact ⟨⟨φ, hbase,
    TauCeti.Model.genericFiberMapOfHom_genericFiberIso_hom_left φ hbase hι⟩, rfl⟩

private theorem exists_separating_model {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (M : TauCeti.Model R K C toK) [M.IsProper]
    {s : ℕ} (p : Fin s → (Spec (.of K) ⟶ C)) (hp : ∀ i, p i ≫ toK = 𝟙 _)
    (hinj : Function.Injective p) :
    ∃ (N : TauCeti.Model R K C toK) (_ : N.IsProper) (f : N ⟶ M),
      Pairwise (fun i j ↦ Disjoint (Set.range (N.extendSection (p i) (hp i)))
        (Set.range (N.extendSection (p j) (hp j)))) ∧
      ∃ T : Finset M.total, (∀ x ∈ T, ∃ i, x =
        M.extendSection (p i) (hp i) (IsLocalRing.closedPoint R)) ∧
        ∀ U : M.total.Opens, Disjoint (U : Set M.total) (T : Set M.total) →
          IsIso (f.hom ∣_ U) := by
  classical
  set T : Finset M.total := Finset.univ.image
    (fun i => M.extendSection (p i) (hp i) (IsLocalRing.closedPoint R)) with hTdef
  have hTmem : ∀ x ∈ T, ∃ i, x =
      M.extendSection (p i) (hp i) (IsLocalRing.closedPoint R) := by
    intro x hx
    rw [hTdef, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨i, rfl⟩
  have hpoints : ∀ z : Spec (.of R), z = IsLocalRing.closedPoint R ∨
      z.asIdeal = ⊥ := by
    intro z
    by_cases hz : z.asIdeal = ⊥
    · exact Or.inr hz
    · left
      have hmax : z.asIdeal = IsLocalRing.maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal (z.isPrime.isMaximal_of_ne_bot hz)
      apply PrimeSpectrum.ext
      exact hmax
  have hgenR : IsGenericPoint (⟨⊥, inferInstance⟩ : Spec (.of R)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro q
    exact ⟨fun _ => Set.mem_univ q, fun _ => (PrimeSpectrum.le_iff_specializes _ _).mp bot_le⟩
  have hηR : genericPoint (Spec (.of R)) = (⟨⊥, inferInstance⟩ : Spec (.of R)) :=
    (genericPoint_spec (α := Spec (.of R))).eq hgenR
  have hmapη : (Spec.map (CommRingCat.ofHom (algebraMap R K))).base
      (genericPoint (Spec (.of K))) = genericPoint (Spec (.of R)) := by
    have hgenK : IsGenericPoint (⟨⊥, inferInstance⟩ : Spec (.of K)) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro q
      exact ⟨fun _ => Set.mem_univ q, fun _ => (PrimeSpectrum.le_iff_specializes _ _).mp bot_le⟩
    have hK : genericPoint (Spec (.of K)) = ⟨⊥, inferInstance⟩ :=
      (genericPoint_spec (α := Spec (.of K))).eq hgenK
    rw [hK, hηR]
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap R K) (⊥ : Ideal K) = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  have hcentre : ∀ {N : TauCeti.Model R K C toK} [N.IsProper] (f : N ⟶ M)
      {a b : Fin s} (hab : p a ≠ p b) {U : M.total.Opens}
      (hU : Disjoint (U : Set M.total) (T : Set M.total)),
      Disjoint ((f.hom ⁻¹ᵁ U : N.total.Opens) : Set N.total)
        (((N.extendSection (p a) (hp a)).ker ⊔
          (N.extendSection (p b) (hp b)).ker).support : Set N.total) := by
    intro N _ f a b hab U hU
    rw [Set.disjoint_left]
    intro y hy hycentre
    have hyU : f.hom.base y ∈ (U : Set M.total) := hy
    have hsupp : (((N.extendSection (p a) (hp a)).ker ⊔
        (N.extendSection (p b) (hp b)).ker).support : Set N.total) =
        Set.range (N.extendSection (p a) (hp a)) ∩
          Set.range (N.extendSection (p b) (hp b)) := by
      simp only [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
        Scheme.Hom.support_ker,
        (N.extendSection (p a) (hp a)).isClosedEmbedding.isClosed_range.closure_eq,
        (N.extendSection (p b) (hp b)).isClosedEmbedding.isClosed_range.closure_eq]
    rw [hsupp] at hycentre
    obtain ⟨⟨z1, hz1⟩, z2, hz2⟩ := hycentre
    have hfx : f.hom.base y = M.extendSection (p a) (hp a) z1 := by
      rw [← hz1]
      exact TauCeti.Model.extendSection_hom_apply f (p a) (hp a) z1
    have hfxb : f.hom.base y = M.extendSection (p b) (hp b) z2 := by
      rw [← hz2]
      exact TauCeti.Model.extendSection_hom_apply f (p b) (hp b) z2
    have hab_eq : M.extendSection (p a) (hp a) z1 =
        M.extendSection (p b) (hp b) z2 := hfx.symm.trans hfxb
    have hz1closed : z1 = IsLocalRing.closedPoint R := by
      by_contra hz1ne
      have hz1bot : z1.asIdeal = ⊥ := by
        rcases hpoints z1 with hcc | hbb
        · exact absurd hcc hz1ne
        · exact hbb
      have h1 : z1 = genericPoint (Spec (.of R)) := by
        apply PrimeSpectrum.ext
        rw [hz1bot, hηR]
      have hσa : M.extendSection (p a) (hp a) (genericPoint (Spec (.of R))) =
          M.genericι (p a (genericPoint (Spec (.of K)))) := by
        have h : (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            M.extendSection (p a) (hp a)).base (genericPoint (Spec (.of K))) =
            (p a ≫ M.genericι).base (genericPoint (Spec (.of K))) := by
          rw [TauCeti.Model.specMap_extendSection]
        simpa only [Scheme.Hom.comp_apply, hmapη] using h
      have hgenmem : M.extendSection (p a) (hp a) z1 ∈ Set.range M.genericι := by
        rw [h1]
        exact ⟨p a (genericPoint (Spec (.of K))), hσa.symm⟩
      obtain ⟨c, hc⟩ := hgenmem
      have hbase : ∀ (r : Spec (.of K) ⟶ C) (hr : r ≫ toK = 𝟙 _) (z : Spec (.of R))
          (hz : M.extendSection r hr z = M.genericι c),
          z = Spec.map (CommRingCat.ofHom (algebraMap R K)) (toK c) := by
        intro r hr z hz
        rw [← TauCeti.AlgebraicGeometry.section_apply (M.extendSection_toBase r hr) z, hz,
          ← Scheme.Hom.comp_apply, M.genericι_toBase, Scheme.Hom.comp_apply]
      obtain rfl : z1 = Spec.map (CommRingCat.ofHom (algebraMap R K)) (toK c) :=
        hbase (p a) (hp a) z1 hc.symm
      obtain rfl : z2 = Spec.map (CommRingCat.ofHom (algebraMap R K)) (toK c) :=
        hbase (p b) (hp b) z2 (hab_eq.symm.trans hc.symm)
      haveI := M.isOpenImmersion_genericι
      have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
          M.extendSection (p a) (hp a) =
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
          M.extendSection (p b) (hp b) :=
        (TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section (M.extendSection_toBase (p a) (hp a))
          (M.extendSection_toBase (p b) (hp b))
          (Spec.map (CommRingCat.ofHom (algebraMap R K))) (toK c)).mpr hab_eq
      rw [TauCeti.Model.specMap_extendSection, TauCeti.Model.specMap_extendSection,
        CategoryTheory.cancel_mono] at hcomp
      exact hab hcomp
    have hfxT : f.hom.base y ∈ (T : Set M.total) := by
      rw [hfx, hz1closed, hTdef]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    exact (Set.disjoint_left.mp hU hyU) hfxT
  have key : ∀ s' : Finset (Fin s × Fin s), (∀ ij ∈ s', p ij.1 ≠ p ij.2) →
      ∃ (N : TauCeti.Model R K C toK) (_ : N.IsProper) (f : N ⟶ M),
        (∀ ij ∈ s', Disjoint (Set.range (N.extendSection (p ij.1) (hp ij.1)))
          (Set.range (N.extendSection (p ij.2) (hp ij.2)))) ∧
        ∀ U : M.total.Opens, Disjoint (U : Set M.total) (T : Set M.total) →
          IsIso (f.hom ∣_ U) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨M, inferInstance, 𝟙 M, by simp, fun U _ => ?_⟩
      show IsIso ((𝟙 M.total) ∣_ U)
      infer_instance
    | insert ij s' _ ih =>
      intro hs
      obtain ⟨N, hNprop, f, hdisjN, hisoN⟩ :=
        ih (fun kl hkl => hs kl (Finset.mem_insert_of_mem hkl))
      haveI : N.IsProper := hNprop
      obtain ⟨a, b⟩ := ij
      have hab : p a ≠ p b := hs (a, b) (Finset.mem_insert_self _ _)
      have hC := N.disjoint_range_genericι_support_ker_sup_ker (hp a) (hp b) hab
      refine ⟨N.blowup _ hC, inferInstance, N.blowupHom _ hC ≫ f, ?_, ?_⟩
      · intro kl hkl
        obtain rfl | hkl := Finset.mem_insert.mp hkl
        · exact N.disjoint_range_extendSection_blowup (hp a) (hp b) hab
        · exact TauCeti.Model.disjoint_range_extendSection_of_hom (N.blowupHom _ hC) _ _
            (hdisjN kl hkl)
      · intro U hU
        haveI h1 : IsIso (((N.extendSection (p a) (hp a)).ker ⊔
            (N.extendSection (p b) (hp b)).ker).blowupToBase ∣_ (f.hom ⁻¹ᵁ U)) :=
          Scheme.IdealSheafData.isIso_blowupToBase_restrict_of_disjoint_support
            ((N.extendSection (p a) (hp a)).ker ⊔ (N.extendSection (p b) (hp b)).ker)
            (hcentre f hab hU)
        haveI h2 : IsIso (f.hom ∣_ U) := hisoN U hU
        show IsIso ((N.blowupHom _ hC ≫ f).hom ∣_ U)
        rw [TauCeti.Model.comp_hom, TauCeti.Model.blowupHom_hom,
          AlgebraicGeometry.morphismRestrict_comp]
        exact @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  obtain ⟨N, hNprop, f, hdisj, hiso⟩ := key
    (Finset.univ.filter fun ij : Fin s × Fin s => ij.1 ≠ ij.2)
    (fun ij hij => hinj.ne (Finset.mem_filter.mp hij).2)
  exact ⟨N, hNprop, f, fun i j hij => hdisj (i, j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩), T, hTmem, hiso⟩

private theorem flat_blowUpToBase_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (toBase : X ⟶ Spec (.of R)) [Flat toBase] :
    Flat (Stacks.AlgebraicGeometry.blowUpToBase I ≫ toBase) := by
  have hdense : Stacks.AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense
      (Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ I.support.compl) := by
    rw [Stacks.Blowup.preimage_compl_support]
    exact Stacks.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _
      (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)
  haveI : AlgebraicGeometry.IsSchemeTheoreticallyDominant
      (Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ I.support.compl).ι :=
    Stacks.AlgebraicGeometry.isSchemeTheoreticallyDominant_of_isSchemeTheoreticallyDense' _ hdense
  haveI : Flat ((Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ I.support.compl).ι ≫
      Stacks.AlgebraicGeometry.blowUpToBase I ≫ toBase) := by
    rw [← Category.assoc, ← morphismRestrict_ι]
    infer_instance
  exact Scheme.Hom.flat_of_isSchemeTheoreticallyDominant_of_flat_comp
    (Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ I.support.compl).ι
    (Stacks.AlgebraicGeometry.blowUpToBase I ≫ toBase)

private theorem flat_comp_pointBlowupChain {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    {X W : Scheme.{u}} {T : Set X} {p : W ⟶ X}
    (h : Stacks.ResolutionOfSurfaces.PointBlowupChain X T W p)
    (toBase : X ⟶ Spec (.of R)) [Flat toBase] :
    Flat (p ≫ toBase) := by
  induction h with
  | refl => simpa using (inferInstance : Flat toBase)
  | step hh w hw hwT ih =>
    rw [Category.assoc]
    haveI := ih
    exact flat_blowUpToBase_comp (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hw⟩) _

/-- On an integral Noetherian scheme of dimension two, the complement of an open set containing
every point of codimension one is a finite set of closed points with local rings of dimension two. -/
private theorem finite_compl_of_codimOne {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hdim : topologicalKrullDim X = 2) (W : X.Opens)
    (hW : ∀ x : X, ringKrullDim (X.presheaf.stalk x) = 1 → x ∈ W) :
    ((W : Set X)ᶜ).Finite ∧ ∀ x ∈ ((W : Set X)ᶜ), IsClosed ({x} : Set X) ∧
      ringKrullDim (X.presheaf.stalk x) = 2 := by
  have hk : Order.krullDim X = 2 := (topologicalKrullDim_eq_krullDim X).symm.trans hdim
  have hle : ∀ x : X, Order.coheight x ≤ 2 := fun x => by
    have h := (Order.coheight_le_krullDim x).trans hk.le
    exact WithBot.coe_le_coe.mp h
  have hgen : genericPoint X ∈ W := by
    obtain ⟨p, hp⟩ := (Order.le_krullDim_iff (α := X) (n := 2)).mp (by rw [hk]; rfl)
    have h2 : (1 : ℕ) < Order.coheight p.head := by
      refine lt_of_lt_of_le ?_ (Order.length_le_coheight_head (p := p))
      rw [hp]; norm_num
    obtain ⟨y, -, hy⟩ := (Order.coe_lt_coheight_iff
      (Stacks.AlgebraicGeometry.coheight_lt_top_of_isLocallyNoetherian X _)).mp h2
    have hyW : y ∈ W := hW y (by rw [ringKrullDim_stalk_eq_coheight, hy]; rfl)
    exact (genericPoint_specializes y).mem_open W.isOpen hyW
  have hpt : ∀ x ∈ ((W : Set X)ᶜ), IsClosed ({x} : Set X) ∧
      ringKrullDim (X.presheaf.stalk x) = 2 := by
    intro x hx
    have h1 : Order.coheight x ≠ 1 := fun h =>
      hx (hW x (by rw [ringKrullDim_stalk_eq_coheight, h]; rfl))
    have hne : genericPoint X ≠ x := fun h => hx (h ▸ hgen)
    have h0 : Order.coheight (genericPoint X) < Order.coheight x :=
      Stacks.AlgebraicGeometry.coheight_lt_coheight_of_specializes X
        (genericPoint_specializes x) hne
    have h2 : Order.coheight x = 2 := by
      refine le_antisymm (hle x) ?_
      have h1' : 1 ≤ Order.coheight x := Order.one_le_iff_pos.mpr (bot_le.trans_lt h0)
      have := Order.add_one_le_of_lt (lt_of_le_of_ne h1' (Ne.symm h1))
      simpa [one_add_one_eq_two] using this
    refine ⟨?_, by rw [ringKrullDim_stalk_eq_coheight, h2]; rfl⟩
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    by_contra hyx
    have hlt := Stacks.AlgebraicGeometry.coheight_lt_coheight_of_specializes X
      (specializes_iff_mem_closure.mpr hy) (fun h => hyx (Set.mem_singleton_iff.mpr h.symm))
    exact absurd (hle y) (not_le.mpr (h2 ▸ hlt))
  exact ⟨Stacks.Examples.NonAlgebraicHomStack.finite_of_isClosed_of_forall_isClosed_singleton
    W.isOpen.isClosed_compl (fun x hx => (hpt x hx).1), hpt⟩


/-- Over a discrete valuation ring, a proper model `N1` mapping to a proper model `M` with regular
local rings is dominated by a proper model whose special fibre is the support of a simple normal
crossings divisor. -/
theorem exists_sncModel_dominating {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    (M : TauCeti.Model R K C (C ↘ Spec (.of K))) (hMproper : M.IsProper)
    (hMreg : ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x))
    (N1 : TauCeti.Model R K C (C ↘ Spec (.of K))) (hN1p : N1.IsProper) (f1 : N1 ⟶ M) :
    ∃ (N : TauCeti.Model R K C (C ↘ Spec (.of K))) (_ : N.IsProper),
      Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R N.toBase)) ∧
        Nonempty (N ⟶ N1) := by
  haveI : M.IsProper := hMproper
  haveI : IsNoetherian M.total := M.isNoetherian_total
  haveI : IsIntegral C := inferInstance
  have hMmodel : Stacks.Models.IsModel (C ↘ Spec (.of K)) M.toBase
      ((Over.forget (Spec (.of K))).mapIso M.genericFiberIso).symm :=
    ⟨inferInstance, inferInstance, inferInstance, Over.w M.genericFiberIso.inv⟩
  have hMint : IsIntegral M.total :=
    Stacks.Models.isIntegral_of_isModel (C ↘ Spec (.of K)) M.toBase _ hMmodel
  haveI : IsIntegral M.total := hMint
  have hgenR : IsGenericPoint (⟨⊥, inferInstance⟩ : Spec (.of R)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro q
    exact ⟨fun _ => Set.mem_univ q, fun _ => (PrimeSpectrum.le_iff_specializes _ _).mp bot_le⟩
  have hηR : genericPoint (Spec (.of R)) = (⟨⊥, inferInstance⟩ : Spec (.of R)) :=
    (genericPoint_spec (α := Spec (.of R))).eq hgenR
  have hηM : M.toBase (genericPoint M.total) = genericPoint (Spec (.of R)) := by
    have hmem : genericPoint M.total ∈ Set.range M.genericι := by
      rw [(genericPoint_spec (α := M.total)).mem_open_set_iff
        M.isOpenImmersion_genericι.isOpen_range]
      exact ⟨M.genericι (genericPoint C), Set.mem_univ _, ⟨genericPoint C, rfl⟩⟩
    obtain ⟨c, hc⟩ := hmem
    rw [← hc, ← Scheme.Hom.comp_apply, M.genericι_toBase, Scheme.Hom.comp_apply]
    have hK : (C ↘ Spec (.of K)) c = (⟨⊥, inferInstance⟩ : Spec (.of K)) :=
      Subsingleton.elim _ _
    rw [hK, hηR]
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap R K) (⊥ : Ideal K) = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  have hsurj : Function.Surjective M.toBase.base := by
    have hclosed : IsClosed (Set.range M.toBase.base) := by
      rw [← Set.image_univ]
      exact M.toBase.isClosedMap Set.univ isClosed_univ
    intro s
    exact (genericPoint_specializes s).mem_closed hclosed ⟨genericPoint M.total, hηM⟩
  haveI : IsDominant M.toBase := ⟨hsurj.denseRange⟩
  have hk : ∃ x : M.total, M.toBase x ∉ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    obtain ⟨x, hx⟩ := hsurj (IsLocalRing.closedPoint R)
    refine ⟨x, ?_⟩
    show M.toBase.base x ∉ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    rw [hx]
    rintro ⟨y, hy⟩
    have h1 : (IsLocalRing.closedPoint R).asIdeal = ⊥ := by
      have := y.isPrime
      rw [← hy]
      show Ideal.comap (algebraMap R K) y.asIdeal = ⊥
      rw [Ideal.eq_bot_of_prime y.asIdeal]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
    exact (IsDiscreteValuationRing.not_a_field (R := R)) h1
  haveI : Stacks.AlgebraicGeometry.IsCurve K (C ↘ Spec (.of K)) :=
    { toIsVariety := ⟨⟩,
      topologicalKrullDim_eq_one := Scheme.IsCurveOver.topologicalKrullDim_eq_one K }
  have hMdim : topologicalKrullDim M.total = 2 :=
    Stacks.Models.topologicalKrullDim_eq_two_of_isModel (C ↘ Spec (.of K)) M.toBase _
      hMmodel hk
  have hMsurf : Stacks.ResolutionOfSurfaces.IsIntegralRegularSurface M.total :=
    ⟨hMint, inferInstance,
      TauCeti.AlgebraicGeometry.isRegular_iff_forall_exists_affineOpens.mp
        (TauCeti.AlgebraicGeometry.isRegular_iff_forall_stalk.mpr ⟨inferInstance, hMreg⟩),
      hMdim⟩
  haveI : N1.IsProper := hN1p
  haveI hf1proper : IsProper f1.hom := by
    haveI : IsProper (f1.hom ≫ M.toBase) := by
      rw [f1.overBase]
      exact hN1p
    exact IsProper.of_comp f1.hom M.toBase
  haveI hN1int : IsIntegral N1.total :=
    Stacks.Models.isIntegral_of_isModel (C ↘ Spec (.of K)) N1.toBase
      ((Over.forget (Spec (.of K))).mapIso N1.genericFiberIso).symm
      ⟨inferInstance, inferInstance, inferInstance, Over.w N1.genericFiberIso.inv⟩
  haveI := M.isOpenImmersion_genericι
  haveI := N1.isOpenImmersion_genericι
  have hf1gen : N1.genericι ≫ f1.hom = M.genericι := TauCeti.Model.genericι_hom f1
  have hN1η : N1.genericι (genericPoint C) = genericPoint N1.total :=
    genericPoint_eq_of_isOpenImmersion N1.genericι
  have hgen : f1.hom (genericPoint N1.total) = genericPoint M.total := by
    rw [← hN1η, ← Scheme.Hom.comp_apply, hf1gen]
    exact genericPoint_eq_of_isOpenImmersion M.genericι
  have hbir : IsIso (f1.hom.stalkMap (genericPoint N1.total)) := by
    rw [← hN1η]
    haveI h1 : IsIso ((N1.genericι ≫ f1.hom).stalkMap (genericPoint C)) := by
      rw [hf1gen]; infer_instance
    rw [Scheme.Hom.stalkMap_comp] at h1
    haveI h2 : IsIso (f1.hom.stalkMap (N1.genericι (genericPoint C)) ≫
        N1.genericι.stalkMap (genericPoint C)) := h1
    exact IsIso.of_isIso_comp_right (f1.hom.stalkMap (N1.genericι (genericPoint C)))
      (N1.genericι.stalkMap (genericPoint C))
  obtain ⟨U, hU1, hUiso⟩ :=
    birational_algSpace_codimension_one_open_scheme_isomorphism_locus
      M.total N1.total f1.hom hgen hbir (fun x => by
        haveI := hMreg x
        exact Stacks.isIntegrallyClosed_of_isRegularLocalRing _)
  haveI := hUiso
  obtain ⟨hTfin, hTpt⟩ := finite_compl_of_codimOne hMdim U hU1
  have hTmem : ∀ x ∈ hTfin.toFinset, x ∈ ((U : Set M.total)ᶜ) :=
    fun x hx => hTfin.mem_toFinset.mp hx
  obtain ⟨W1, p1, hchain1, g1, hg1⟩ :=
    Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_factorization_of_isProper
      hTfin.toFinset U (by rw [hTfin.coe_toFinset, compl_compl])
      (fun x hx => (hTpt x (hTmem x hx)).1) (fun x _ => hMreg x)
      (fun x hx => (hTpt x (hTmem x hx)).2) f1.hom
  obtain ⟨hW1surf, hp1proper⟩ :=
    Stacks.ResolutionOfSurfaces.isIntegralRegularSurface_and_isProper_of_pointBlowupChain_unconditional
      hchain1 hMsurf
  haveI : IsProper p1 := hp1proper
  have hflat1 : Flat (p1 ≫ M.toBase) := flat_comp_pointBlowupChain hchain1 M.toBase
  have hbir1 : Stacks.AlgebraicGeometry.IsBirational p1 :=
    Stacks.ResolutionOfSurfaces.isBirational_of_pointBlowupChain_of_isIntegralRegularSurface
      hchain1 hMsurf
  haveI : IsNoetherian W1 := hW1surf.isNoetherian
  obtain ⟨N2, hN2p, f2, hN2total, hf2hom, hN2toBase⟩ :=
    exists_model_hom_of_proper_birational M hMreg inferInstance
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K).le
      (fun x => Stacks.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk hW1surf.isRegular x) hW1surf.isIntegral p1 hflat1 hbir1
  haveI : N2.IsProper := hN2p
  subst hN2total
  obtain ⟨hN2N1, -⟩ := exists_hom_of_hom_comp f2 f1 g1 (by simpa [hf2hom] using hg1)
  -- embedded resolution on W1
  let Z : N2.total.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    ⟨Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)),
      (TauCeti.isClosedImmersion_specialFiberι R
        (p1 ≫ M.toBase)).isClosedEmbedding.isClosed_range⟩
  have hZnowhere : IsNowhereDense (Z.support : Set N2.total) := by
    haveI : IsIntegral N2.total := hW1surf.isIntegral
    have hηW1 : p1 (genericPoint N2.total) = genericPoint M.total := by
      have hmem : p1 (genericPoint N2.total) ∈ genericPoints M.total := by
        apply hbir1.bijOn.mapsTo
        rw [genericPoints_eq_singleton]
        exact Set.mem_singleton _
      rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hmem
    have hηnotclosed : genericPoint (Spec (.of R)) ≠ IsLocalRing.closedPoint R := by
      intro hcon
      have hηRbot : (genericPoint (Spec (.of R))).asIdeal = ⊥ := by rw [hηR]
      rw [hcon] at hηRbot
      exact (IsDiscreteValuationRing.not_a_field (R := R)) hηRbot
    have hZsupp2 : (Z.support : Set N2.total) =
        Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)) := by
      show ((Scheme.IdealSheafData.vanishingIdeal
        ⟨Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)),
          (TauCeti.isClosedImmersion_specialFiberι R
            (p1 ≫ M.toBase)).isClosedEmbedding.isClosed_range⟩).support : Set N2.total) =
        Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase))
      rw [Scheme.IdealSheafData.support_vanishingIdeal]
      rfl
    rw [hZsupp2]
    show interior (closure (Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)))) = ∅
    rw [(TauCeti.isClosedImmersion_specialFiberι R
      (p1 ≫ M.toBase)).isClosedEmbedding.isClosed_range.closure_eq]
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have hηmem : genericPoint N2.total ∈
        interior (Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase))) :=
      (genericPoint_specializes y).mem_open isOpen_interior hy
    rw [TauCeti.range_specialFiberι] at hηmem
    have hηmem2 : genericPoint N2.total ∈ (p1 ≫ M.toBase) ⁻¹' {IsLocalRing.closedPoint R} :=
      interior_subset hηmem
    have hηmem3 : (p1 ≫ M.toBase) (genericPoint N2.total) ∈
        {IsLocalRing.closedPoint R} := Set.mem_preimage.mp hηmem2
    have hcomp : (p1 ≫ M.toBase) (genericPoint N2.total) =
        genericPoint (Spec (.of R)) := by
      rw [Scheme.Hom.comp_apply, hηW1]
      exact hηM
    rw [hcomp] at hηmem3
    exact hηnotclosed (Set.mem_singleton_iff.mp hηmem3)
  haveI : IsNoetherian N2.total := N2.isNoetherian_total
  have hres : ∀ C : irreducibleComponents Z.subscheme,
      topologicalKrullDim (Stacks.Divisors.componentIdeal Z C).subscheme = 1 →
      ∃ P g, Stacks.ResolutionOfSurfaces.PointBlowupChain
        (Stacks.Divisors.componentIdeal Z C).subscheme Set.univ P g ∧
        Stacks.AlgebraicGeometry.IsRegular P := by
    intro C hdimC
    haveI hred : AlgebraicGeometry.IsReduced
        (Stacks.Divisors.componentIdeal Z C).subscheme :=
      AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
    haveI hirr : IrreducibleSpace (Stacks.Divisors.componentIdeal Z C).subscheme := by
      apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.irreducibleSpace_subscheme
      rw [Stacks.Divisors.range_subschemeι_componentIdeal]
      exact C.property.1.image Z.subschemeι.base Z.subschemeι.continuous.continuousOn
    haveI : IsIntegral (Stacks.Divisors.componentIdeal Z C).subscheme :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    haveI : IsNoetherian (Stacks.Divisors.componentIdeal Z C).subscheme :=
      isNoetherian_of_finiteType (Stacks.Divisors.componentIdeal Z C).subschemeι
    have hZsupp : (Z.support : Set N2.total) =
        Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)) := by
      show ((Scheme.IdealSheafData.vanishingIdeal
        ⟨Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)),
          (TauCeti.isClosedImmersion_specialFiberι R
            (p1 ≫ M.toBase)).isClosedEmbedding.isClosed_range⟩).support : Set N2.total) =
        Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase))
      rw [Scheme.IdealSheafData.support_vanishingIdeal]
      rfl
    have hfY : ∀ y : (Stacks.Divisors.componentIdeal Z C).subscheme,
        ((Stacks.Divisors.componentIdeal Z C).subschemeι ≫ N2.toBase) y =
          IsLocalRing.closedPoint R := by
      intro y
      have hmem1 : (Stacks.Divisors.componentIdeal Z C).subschemeι y ∈
          Set.range (Stacks.Divisors.componentIdeal Z C).subschemeι := ⟨y, rfl⟩
      rw [Stacks.Divisors.range_subschemeι_componentIdeal] at hmem1
      have hmem2 : (Stacks.Divisors.componentIdeal Z C).subschemeι y ∈
          (Z.support : Set N2.total) := by
        rw [← Z.range_subschemeι]
        obtain ⟨c, -, hcc⟩ := hmem1
        exact ⟨c, hcc⟩
      rw [hZsupp, TauCeti.range_specialFiberι] at hmem2
      have hN2t : N2.toBase = p1 ≫ M.toBase := by simp [hN2toBase]
      rw [Scheme.Hom.comp_apply, hN2t]
      exact Set.mem_singleton_iff.mp hmem2
    have hsurjk : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R)) :=
      Ideal.Quotient.mk_surjective
    haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap R (IsLocalRing.ResidueField R)))) :=
      AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hsurjk
    have hrangesub : Set.range ((Stacks.Divisors.componentIdeal Z C).subschemeι ≫
        N2.toBase) ⊆ Set.range (Spec.map (CommRingCat.ofHom
          (algebraMap R (IsLocalRing.ResidueField R)))) := by
      have hSpecK : ∀ z : Spec (.of (IsLocalRing.ResidueField R)),
          Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) z =
            IsLocalRing.closedPoint R := by
        intro z
        have hzbot : z.asIdeal = ⊥ := by
          have := z.isPrime
          exact Ideal.eq_bot_of_prime z.asIdeal
        apply PrimeSpectrum.ext
        show Ideal.comap (algebraMap R (IsLocalRing.ResidueField R)) z.asIdeal =
          IsLocalRing.maximalIdeal R
        rw [hzbot]
        ext a
        change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) a = 0 ↔
          a ∈ IsLocalRing.maximalIdeal R
        rw [Ideal.Quotient.eq_zero_iff_mem]
      rintro _ ⟨y, rfl⟩
      rw [hfY y]
      exact ⟨genericPoint (Spec (.of (IsLocalRing.ResidueField R))), hSpecK _⟩
    set g : (Stacks.Divisors.componentIdeal Z C).subscheme ⟶
        Spec (.of (IsLocalRing.ResidueField R)) :=
      Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced _ _ hrangesub with hgdef
    have hfac : g ≫ Spec.map (CommRingCat.ofHom
        (algebraMap R (IsLocalRing.ResidueField R))) =
        (Stacks.Divisors.componentIdeal Z C).subschemeι ≫ N2.toBase :=
      Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac _ _ _
    haveI : IsSeparated g := by
      haveI : IsSeparated (g ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (IsLocalRing.ResidueField R)))) := by
        rw [hfac]
        infer_instance
      exact IsSeparated.of_comp g (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))
    haveI : LocallyOfFiniteType g := by
      haveI : LocallyOfFiniteType (g ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (IsLocalRing.ResidueField R)))) := by
        rw [hfac]
        infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp g (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))
    haveI : QuasiCompact g := by
      haveI : QuasiCompact (g ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (IsLocalRing.ResidueField R)))) := by
        rw [hfac]
        infer_instance
      exact AlgebraicGeometry.QuasiCompact.of_comp g (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))
    haveI : Stacks.AlgebraicGeometry.IsVariety (IsLocalRing.ResidueField R) g :=
      { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
        toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
    have hfin : AlgebraicGeometry.IsFinite (Stacks.AlgebraicGeometry.Scheme.normalization
        (Stacks.Divisors.componentIdeal Z C).subscheme
        (Stacks.ResolutionOfSurfaces.finite_irreducibleComponents_isCompactOpen_of_isNoetherian)) :=
      Stacks.AlgebraicGeometry.isFinite_normalization_of_isVariety _ g _
    obtain ⟨P, g, hPg⟩ := ((Stacks.AlgebraicGeometry.resolveCurve_tfae
      (Stacks.Divisors.componentIdeal Z C).subscheme hdimC).out 4 3).mp hfin
    exact ⟨P, g, hPg⟩
  obtain ⟨W2, f2map, hchain2, _hcart, ⟨hW2loc, D, hDstrict, hDsupp⟩⟩ :=
    Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_comap_support_eq_isStrictNormalCrossings
      N2.total hW1surf.isRegular hW1surf.topologicalKrullDim_eq Z hZnowhere hres
  obtain ⟨hW2surf, hf2proper⟩ :=
    Stacks.ResolutionOfSurfaces.isIntegralRegularSurface_and_isProper_of_pointBlowupChain_unconditional
      hchain2 hW1surf
  haveI : IsProper f2map := hf2proper
  have hbir2 : Stacks.AlgebraicGeometry.IsBirational (f2map ≫ p1) :=
    (Stacks.ResolutionOfSurfaces.isBirational_of_pointBlowupChain_of_isIntegralRegularSurface
      hchain2 hW1surf).comp hbir1
  haveI : IsProper (f2map ≫ p1) := inferInstance
  have hflat2 : Flat ((f2map ≫ p1) ≫ M.toBase) := by
    rw [Category.assoc]
    haveI : Flat (p1 ≫ M.toBase) := hflat1
    exact flat_comp_pointBlowupChain hchain2 (p1 ≫ M.toBase)
  haveI : IsNoetherian W2 := hW2surf.isNoetherian
  obtain ⟨N, hNp, fN, hNtotal, hfNhom, hNtoBase⟩ :=
    exists_model_hom_of_proper_birational M hMreg inferInstance
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K).le
      (fun x => Stacks.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk hW2surf.isRegular x) hW2surf.isIntegral (f2map ≫ p1) hflat2 hbir2
  haveI : N.IsProper := hNp
  subst hNtotal
  obtain ⟨hNN2, -⟩ := exists_hom_of_hom_comp fN f2 f2map (by simp [hfNhom, hf2hom])
  refine ⟨N, hNp, ?_, ⟨hNN2 ≫ hN2N1⟩⟩
  haveI : IsNoetherian N.total := N.isNoetherian_total
  have hW2reg : ∀ x : N.total, IsRegularLocalRing (N.total.presheaf.stalk x) :=
    fun x => Stacks.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk hW2surf.isRegular x
  have hsnc := isSncDivisor_support_of_isStrictNormalCrossingsDivisor hW2reg D hDstrict
  have hZsuppF : (Z.support : Set N2.total) =
      Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)) := by
    show ((Scheme.IdealSheafData.vanishingIdeal
      ⟨Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase)),
        (TauCeti.isClosedImmersion_specialFiberι R
          (p1 ≫ M.toBase)).isClosedEmbedding.isClosed_range⟩).support : Set N2.total) =
      Set.range (TauCeti.specialFiberι R (p1 ≫ M.toBase))
    rw [Scheme.IdealSheafData.support_vanishingIdeal]
    rfl
  have hset : Set.range (TauCeti.specialFiberι R N.toBase) = (D.support : Set N.total) := by
    rw [TauCeti.range_specialFiberι, hNtoBase, ← hDsupp]
    ext y
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply, Scheme.IdealSheafData.support_comap]
    show _ ↔ f2map y ∈ (Z.support : Set N2.total)
    rw [hZsuppF, TauCeti.range_specialFiberι]
    simp [Scheme.Hom.comp_apply]
  rwa [← hset] at hsnc

/-- Pairwise distinct markings can be separated on a further proper model while retaining an
SNC special fibre. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model.markings_separated"]
theorem separateMarkings_preservingSnc {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    (M : TauCeti.Model R K C (C ↘ Spec (.of K)))
    (hMproper : M.IsProper)
    (hMsnc : Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)))
    {s : ℕ} (p : Fin s → (Spec (.of K) ⟶ C))
    (hp : ∀ i, p i ≫ (C ↘ Spec (.of K)) = 𝟙 _)
    (hinj : Function.Injective p) :
    ∃ (N : TauCeti.Model R K C (C ↘ Spec (.of K)))
      (_ : N.IsProper),
      Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R N.toBase)) ∧
      ∃ f : N ⟶ M,
        Pairwise fun i j ↦ Disjoint (Set.range (N.extendSection (p i) (hp i)))
          (Set.range (N.extendSection (p j) (hp j))) := by
  haveI : M.IsProper := hMproper
  haveI : IsNoetherian M.total := M.isNoetherian_total
  have hMreg : ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x) :=
    fun x => isRegularLocalRing_stalk_of_isSncDivisor hMsnc x
  obtain ⟨N1, hN1p, f1, hdisj1, -⟩ := exists_separating_model M p hp hinj
  obtain ⟨N, hN, hsnc, ⟨h⟩⟩ := exists_sncModel_dominating M hMproper hMreg N1 hN1p f1
  exact ⟨N, hN, hsnc, h ≫ f1, fun i j hij =>
    TauCeti.Model.disjoint_range_extendSection_of_hom h (hp i) (hp j) (hdisj1 hij)⟩

end HodgeAtoms.Stack

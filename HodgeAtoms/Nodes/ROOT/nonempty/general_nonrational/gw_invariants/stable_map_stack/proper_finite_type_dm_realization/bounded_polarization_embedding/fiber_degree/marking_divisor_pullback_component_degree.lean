module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.pullback_dual_euler_degree_eq_finrank_comap
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.GenericPoints
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.MeetLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import Hironaka.Algebra.RegularSmooth.Regular
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.ClosedPointsOfProductOverField
import TauCeti.Algebra.Module.Equiv.Length
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbol.OrderMinimalPrimes
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
import Hironaka.Scheme.Smooth.GraphCompletion

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For an `n`-pointed prestable family of curves over an algebraically closed field, with
    pairwise disjoint marking sections contained in the smooth locus, the pullback of the marking
    divisor line `𝒪(x₁ + ⋯ + xₙ)` (the dual of the marking ideal sheaf) to the normalization of an
    irreducible component `v` has Euler-characteristic degree equal to the number of points of that
    normalization lying over the markings. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree"]
theorem marking_divisor_pullback_component_degree
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (v : Set C.total) (hv : v ∈ irreducibleComponents C.total) :
    let g := C.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
    let I := C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)) =
      ({x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard : ℤ) := by
  classical
  -- The component, its generic point, the residue-field morphism and its normalization.
  set η : C.total := hv.1.genericPoint with hηdef
  set g := C.total.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  set I₀ : C.total.IdealSheafData := ∏ i, (C.marking i).ker with hI₀def
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
  have hIeff : I₀.IsEffectiveCartier :=
    C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  haveI hνfin : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField K C.toBase η
  haveI hproper : IsProper (ν ≫ C.toBase) := inferInstance
  haveI hproperOver : IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ C.toBase))
  have hft : (InvertibleSheaf.trivial g.normalization).obj.IsFiniteType := by
    rw [InvertibleSheaf.trivial_obj]; infer_instance
  haveI hH1 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_of_isProper K g.normalization _ 1
  haveI hH0 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 0) :=
    finiteDimensional_cohomology_of_isProper K g.normalization _ 0
  -- The pullback ideal is effective Cartier: the generic point of the normalization
  -- lies over the generic point of the component, which is not on any marking.
  haveI : AlgebraicGeometry.IsIntegral g.normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField η
  have hJ : (I₀.comap ν).IsEffectiveCartier := by
    refine hIeff.comap_of_isIntegral ν ?_
    -- The generic point of the normalization maps to `η`.
    have hνgen : ν (genericPoint g.normalization) = η := by
      have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
        have hd := g.toNormalization.denseRange
        rw [IsGenericPoint]
        have hrange : Set.range ⇑g.toNormalization.base =
            {g.toNormalization default} := by
          ext y
          constructor
          · rintro ⟨s, rfl⟩
            rw [Set.mem_singleton_iff]
            congr 1
            exact Subsingleton.elim s default
          · intro hy
            rw [Set.mem_singleton_iff] at hy
            exact ⟨default, hy.symm⟩
        rw [← hrange]
        exact hd.closure_range
      have h1 : g.toNormalization default = genericPoint g.normalization :=
        hgen.eq (genericPoint_spec _)
      rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
      exact Scheme.fromSpecResidueField_apply η default
    rw [hνgen]
    -- `η` is a generic point of a component, so it is not on the effective Cartier divisor.
    rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    intro hxI
    have hgenη : η ∈ genericPoints C.total := by
      have hcl := hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
      show closure {η} ∈ irreducibleComponents C.total
      rw [hcl]
      exact hv
    obtain ⟨U, hUmem, a, ha, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff I₀).mp hIeff η
    set p := U.property.primeIdealOf ⟨η, hUmem⟩ with hp
    have hsub : (I₀.ideal U : Set Γ(C.total, U.val)) ⊆ p.asIdeal := by
      have hz : U.property.fromSpec p ∈
          C.total.zeroLocus (U := U.val) (I₀.ideal U) := by
        rw [hp, U.property.fromSpec_primeIdealOf]
        exact (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := U) hUmem).mp hxI
      exact (U.property.fromSpec_preimage_zeroLocus (I₀.ideal U)).subset hz
    have hap : a ∈ p.asIdeal := hsub (by rw [hUa]; exact Ideal.subset_span rfl)
    have hmin : p.asIdeal ∈ minimalPrimes Γ(C.total, U.val) := by
      haveI : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
      have hgen : p ∈ genericPoints (PrimeSpectrum Γ(C.total, U.val)) := by
        rw [hp]
        exact Stacks.mem_genericPoints_of_mem_genericPoints_image
          U.property.fromSpec.base U.property.fromSpec.continuous
          U.property.fromSpec.isOpenEmbedding.injective
          (by rw [U.property.fromSpec_primeIdealOf]; exact hgenη)
      simpa using
        (PrimeSpectrum.vanishingIdeal_mem_minimalPrimes (s := ({p} : Set _))).2 hgen
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hap hmin
      ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha)
  -- The support of the marking ideal is the union of the marking points.
  have hsuppker : ∀ j : Fin n,
      (((C.marking j).ker).support : Set C.total) = Set.range (C.marking j) := by
    intro j
    rw [Scheme.Hom.support_ker]
    exact ((Scheme.Hom.isClosedEmbedding (C.marking j)).isClosed_range).closure_eq
  have hmemI : ∀ x : C.total, x ∈ I₀.support ↔
      ∃ j : Fin n, x ∈ Set.range (C.marking j) := by
    intro x
    have hprod : I₀.support =
        Finset.univ.sup (fun j => ((C.marking j).ker).support) := by
      rw [hI₀def, Scheme.IdealSheafData.support_finset_prod]
    rw [hprod]
    simp only [TopologicalSpace.Closeds.mem_finset_sup, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by rwa [← hsuppker j]⟩
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      show x ∈ (((C.marking j).ker).support : Set C.total)
      rw [hsuppker j]
      exact hj
  -- Hence the support of the pullback ideal is the set in the statement, and it is finite.
  have hsupp : (((I₀.comap ν).support) : Set g.normalization) =
      {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)} := by
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, SetLike.mem_coe, Set.mem_preimage,
      Set.mem_setOf_eq]
    exact hmemI (ν x)
  have hsuppfin : (((I₀.comap ν).support) : Set g.normalization).Finite := by
    rw [hsupp]
    have hU : {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)} =
        ⋃ j : Fin n, ν ⁻¹' Set.range (C.marking j) := by
      ext x
      simp [Set.mem_iUnion]
    rw [hU]
    exact Set.finite_iUnion fun j => ν.finite_preimage (Set.toFinite _)
  -- The vanishing subscheme of the pullback ideal is finite over `Spec K`.
  haveI hlocft : LocallyOfFiniteType (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ C.toBase))
  haveI hZfin : IsFinite ((I₀.comap ν).subschemeι ≫ (g.normalization ↘ Spec (.of K))) :=
    Scheme.IdealSheafData.isFinite_subschemeι_comp_of_finite_support K _ hsuppfin
  have heuler := BlowupCoefficientRings.pullbackDualEulerDegreeEqFinrankComap
    (k := K) ν I₀ hIeff hJ (default : Spec (.of K))
  haveI : AlgebraicGeometry.IsReduced C.total :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.toBase)).isReduced
  haveI : AlgebraicGeometry.IsNoetherian C.total := {
    __ := LocallyOfFiniteType.isLocallyNoetherian C.toBase
    __ := QuasiCompact.compactSpace_of_compactSpace C.toBase }
  have hcompfin : (irreducibleComponents C.total).Finite :=
    finite_irreducibleComponents_of_isNoetherian
  -- The stalk map of `ν` is bijective at any point over a marking point on `v`:
  -- `ν` is an isomorphism over a small affine neighbourhood of the marking point
  -- contained in `v` and in the smooth locus.
  have hstalkν : ∀ (j : Fin n) (x : g.normalization),
      ν x = C.marking j default → Function.Bijective (ν.stalkMap x).hom := by
    intro j x hx
    have hνgen : ν (genericPoint g.normalization) = η := by
      have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
        have hd := g.toNormalization.denseRange
        rw [IsGenericPoint]
        have hrange : Set.range ⇑g.toNormalization.base =
            {g.toNormalization default} := by
          ext y
          constructor
          · rintro ⟨s, rfl⟩
            rw [Set.mem_singleton_iff]
            congr 1
            exact Subsingleton.elim s default
          · intro hy
            rw [Set.mem_singleton_iff] at hy
            exact ⟨default, hy.symm⟩
        rw [← hrange]
        exact hd.closure_range
      have h1 : g.toNormalization default = genericPoint g.normalization :=
        hgen.eq (genericPoint_spec _)
      rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
      exact Scheme.fromSpecResidueField_apply η default
    have hm_v : C.marking j default ∈ v := by
      have hηcl : closure {η} = v :=
        hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
      have hsp : η ⤳ C.marking j default := by
        have h1 : genericPoint g.normalization ⤳ x :=
          (genericPoint_spec _).specializes (Set.mem_univ x)
        have h2 := h1.map ν.continuous
        rwa [hνgen, hx] at h2
      have hmem := specializes_iff_mem_closure.mp hsp
      rwa [hηcl] at hmem
    have hm_smooth : C.marking j default ∈ C.toBase.smoothLocus :=
      C.range_marking_subset_smoothLocus j ⟨default, rfl⟩
    haveI : IsDomain (C.total.presheaf.stalk (C.marking j default)) := by
      have hreg : IsRegularLocalRing
          (C.total.presheaf.stalk (C.marking j default)) :=
        Scheme.isRegularAt_iff.mp
          (Scheme.isRegularAt_of_mem_smoothLocus C.toBase hm_smooth)
      exact TauCeti.IsRegularLocalRing.isDomain
    have huniq : ∀ W ∈ irreducibleComponents C.total,
        C.marking j default ∈ W → W = v := by
      intro W hW hmW
      have hEq := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
        (C.marking j default) (Z₁ := ⟨v, hv⟩) (Z₂ := ⟨W, hW⟩) hm_v hmW
      exact (congrArg Subtype.val hEq).symm
    -- A small affine neighbourhood of the marking point inside `v ∩ smoothLocus`.
    obtain ⟨V, hVaff, hmV, hVsmooth, hVsub, hVdisj⟩ :
        ∃ V : C.total.Opens, IsAffineOpen V ∧ C.marking j default ∈ V ∧
          V ≤ C.toBase.smoothLocus ∧ (V : Set C.total) ⊆ v ∧
          ∀ W ∈ irreducibleComponents C.total, W ≠ v →
            Disjoint (V : Set C.total) W := by
      let other : Set (Set C.total) := {W ∈ irreducibleComponents C.total | W ≠ v}
      let bad : Set C.total := ⋃ W ∈ other, W
      have hother_fin : other.Finite := hcompfin.subset fun _ h => h.1
      have hbad_cl : IsClosed bad :=
        hother_fin.isClosed_biUnion fun W hW =>
          isClosed_of_mem_irreducibleComponents W hW.1
      have hm_not_bad : C.marking j default ∉ bad := by
        simp only [bad, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro W hW hmW
        exact hW.2 (huniq W hW.1 hmW)
      let W0 : C.total.Opens :=
        ⟨(C.toBase.smoothLocus : Set C.total) \ bad,
          C.toBase.smoothLocus.isOpen.sdiff hbad_cl⟩
      obtain ⟨V, hVaff, hmV, hVW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp C.total.isBasis_affineOpens
          (U := W0) ⟨hm_smooth, hm_not_bad⟩
      refine ⟨V, hVaff, hmV, fun y hy => (hVW hy).1, ?_, ?_⟩
      · intro y hyV
        have hcomp : (⟨irreducibleComponent y,
            irreducibleComponent_mem_irreducibleComponents y⟩ :
            {W // W ∈ irreducibleComponents C.total}) = ⟨v, hv⟩ := by
          by_contra hne
          exact (hVW hyV).2 (Set.mem_biUnion
            ⟨irreducibleComponent_mem_irreducibleComponents y,
              fun h => hne (Subtype.ext h)⟩ mem_irreducibleComponent)
        have hyc : irreducibleComponent y = v := congrArg Subtype.val hcomp
        exact hyc ▸ mem_irreducibleComponent
      · intro W hW hne
        rw [Set.disjoint_left]
        intro y hyV hyW
        exact (hVW hyV).2 (Set.mem_biUnion ⟨hW, hne⟩ hyW)
    have hηcl : closure {η} = v :=
      hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
    have hηV : η ∈ V := by
      have hsp : η ⤳ C.marking j default :=
        specializes_iff_mem_closure.mpr (hηcl.symm ▸ hm_v)
      exact hsp.mem_open V.isOpen hmV
    haveI : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
    have hp0_bot : (hVaff.primeIdealOf ⟨η, hηV⟩).asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have ha_all : ∀ P : PrimeSpectrum Γ(C.total, V), a ∈ P.asIdeal := by
        intro P
        have hyV : hVaff.fromSpec P ∈ V := hVaff.range_fromSpec.subset ⟨P, rfl⟩
        have hyZ0 : hVaff.fromSpec P ∈ v := hVsub hyV
        have hsp : η ⤳ hVaff.fromSpec P :=
          specializes_iff_mem_closure.mpr (hηcl.symm ▸ hyZ0)
        have hspV : (⟨η, hηV⟩ : V) ⤳ ⟨hVaff.fromSpec P, hyV⟩ :=
          Topology.IsInducing.subtypeVal.specializes_iff.mp hsp
        have hPeq : hVaff.primeIdealOf ⟨hVaff.fromSpec P, hyV⟩ = P :=
          hVaff.fromSpec.isOpenEmbedding.injective
            (hVaff.fromSpec_primeIdealOf ⟨hVaff.fromSpec P, hyV⟩)
        have hsp' : hVaff.primeIdealOf ⟨η, hηV⟩ ⤳ P := by
          rw [← hPeq]
          exact hspV.map hVaff.isoSpec.hom.continuous
        exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp' ha
      have ha_nil : a ∈ nilradical Γ(C.total, V) := by
        rw [nilradical_eq_sInf]
        exact Ideal.mem_sInf.mpr fun I hI => ha_all ⟨I, hI⟩
      have : _root_.IsReduced Γ(C.total, V) := inferInstance
      exact IsReduced.eq_zero a ha_nil
    have hbot_prime : (⊥ : Ideal Γ(C.total, V)).IsPrime :=
      hp0_bot ▸ (hVaff.primeIdealOf ⟨η, hηV⟩).isPrime
    haveI : IsDomain Γ(C.total, V) := by
      have : Nontrivial Γ(C.total, V) :=
        ⟨⟨0, 1, fun h => hbot_prime.ne_top (eq_top_iff.mpr fun r _ => by
          rw [← mul_one r, ← h, mul_zero]; exact Ideal.zero_mem _)⟩⟩
      have : NoZeroDivisors Γ(C.total, V) := ⟨fun hab => by
        simpa [Ideal.mem_bot] using
          hbot_prime.mem_or_mem (show _ ∈ (⊥ : Ideal _) from hab)⟩
      exact NoZeroDivisors.to_isDomain _
    haveI : IsIntegrallyClosed Γ(C.total, V) := by
      refine hVaff.isIntegrallyClosed_iff_forall_stalk.mpr fun y hy => ?_
      have : IsRegularLocalRing (C.total.presheaf.stalk y) :=
        Scheme.isRegularAt_iff.mp
          (Scheme.isRegularAt_of_mem_smoothLocus C.toBase (hVsmooth hy))
      have : IsRegularRing (C.total.presheaf.stalk y) :=
        TauCeti.isRegularRing_of_isRegularLocalRing
      exact TauCeti.IsRegularRing.isIntegrallyClosed _
    letI := (g.app V).hom.toAlgebra
    haveI : IsFractionRing Γ(C.total, V)
        Γ(Spec (C.total.residueField η), g ⁻¹ᵁ V) := by
      let e2 : Γ(Spec (C.total.residueField η), g ⁻¹ᵁ V) ≅
          C.total.residueField η :=
        C.total.residueFieldSectionsIso η hηV
      have he2_comm : g.app V ≫ e2.hom = C.total.evaluation V η hηV :=
        Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom η hηV
      let := C.total.presheaf.algebra_section_stalk ⟨η, hηV⟩
      have := hVaff.isLocalization_stalk ⟨η, hηV⟩
      have hpc : (hVaff.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl =
          nonZeroDivisors Γ(C.total, V) := by
        ext r
        simp [hp0_bot, mem_nonZeroDivisors_iff_ne_zero]
      have hfracstalk : IsFractionRing Γ(C.total, V)
          (C.total.presheaf.stalk η) := by
        unfold IsFractionRing
        rwa [← hpc]
      have hres_bij : Function.Bijective (C.total.residue η).hom := by
        refine ⟨?_, IsLocalRing.residue_surjective⟩
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨⟨a, b⟩, hz_eq⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors Γ(C.total, V)) z
        dsimp only at hz_eq
        subst hz_eq
        by_contra hne
        have ha0 : a ≠ 0 := by
          intro ha
          apply hne
          rw [ha, IsLocalization.mk'_zero]
        have ha_mem : a ∈ nonZeroDivisors Γ(C.total, V) :=
          mem_nonZeroDivisors_iff_ne_zero.mpr ha0
        have hu_a : IsUnit (algebraMap Γ(C.total, V) (C.total.presheaf.stalk η) a) :=
          IsLocalization.map_units (C.total.presheaf.stalk η) ⟨a, ha_mem⟩
        have hu_z : IsUnit (IsLocalization.mk' (C.total.presheaf.stalk η) a b) :=
          isUnit_of_mul_isUnit_right
            (x := algebraMap Γ(C.total, V) (C.total.presheaf.stalk η) b.1)
            (by rw [IsLocalization.mk'_spec' (M := nonZeroDivisors Γ(C.total, V))]; exact hu_a)
        have hmem_max : IsLocalization.mk' (C.total.presheaf.stalk η) a b ∈
            IsLocalRing.maximalIdeal (C.total.presheaf.stalk η) :=
          (IsLocalRing.residue_eq_zero_iff _).mp hz
        exact (IsLocalRing.notMem_maximalIdeal.mpr hu_z) hmem_max
      haveI : IsIso (C.total.residue η) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hres_bij
      let e3 : C.total.presheaf.stalk η ≅
          Γ(Spec (C.total.residueField η), g ⁻¹ᵁ V) :=
        asIso (C.total.residue η) ≪≫ e2.symm
      have he3_comm : C.total.presheaf.germ V η hηV ≫ e3.hom = g.app V := by
        dsimp only [e3, Iso.trans_hom, asIso_hom, Iso.symm_hom]
        rw [← Category.assoc, C.total.germ_residue η hηV, Iso.comp_inv_eq]
        exact he2_comm.symm
      unfold IsFractionRing
      exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors Γ(C.total, V))
        (AlgEquiv.ofRingEquiv (e := e3.commRingCatIsoToRingEquiv) fun a => by
          change e3.hom (C.total.presheaf.germ V η hηV a) = g.app V a
          rw [← CommRingCat.comp_apply, he3_comm])
    haveI : IsIso (ν ∣_ V) := by
      rw [isIso_morphismRestrict_iff_isIso_app _ hVaff,
        Scheme.Hom.fromNormalization_app _ hVaff]
      have hbij : Function.Bijective
          (algebraMap Γ(C.total, V)
            (integralClosure Γ(C.total, V)
              Γ(Spec (C.total.residueField η), g ⁻¹ᵁ V))) := by
        refine ⟨fun a b hab =>
          IsFractionRing.injective Γ(C.total, V) _ (congrArg Subtype.val hab),
          fun ⟨s, hs⟩ => ?_⟩
        obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
        exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩
      have : IsIso (CommRingCat.ofHom (algebraMap Γ(C.total, V)
          (integralClosure Γ(C.total, V)
            Γ(Spec (C.total.residueField η), g ⁻¹ᵁ V)))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hbij
      infer_instance
    have hxV : x ∈ ν ⁻¹ᵁ V := by
      show ν x ∈ V
      rw [hx]
      exact hmV
    haveI := HodgeAtoms.isIso_stalkMap_of_isIso_restrict ν V ⟨x, hxV⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hfinrank : (((I₀.comap ν).subschemeι ≫ (g.normalization ↘ Spec (.of K))).finrank
        (default : Spec (.of K)) : ℤ) =
      ({x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard : ℤ) := by
    set Z := (I₀.comap ν).subscheme with hZdef
    set fZ := (I₀.comap ν).subschemeι ≫ (g.normalization ↘ Spec (.of K)) with hfZdef
    haveI : Finite Z := Stacks.AlgebraicGeometry.finite_of_isFinite_over_field K fZ
    haveI : Fintype Z := Fintype.ofFinite Z
    have hterm : ∀ z : Z, fZ.residueDegree z *
        (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat = 1 := by
      intro z
      obtain ⟨j, hj⟩ : ∃ j : Fin n,
          ν ((I₀.comap ν).subschemeι z) ∈ Set.range (C.marking j) := by
        have hmem : (I₀.comap ν).subschemeι z ∈
            (((I₀.comap ν).support) : Set g.normalization) := by
          rw [← (I₀.comap ν).range_subschemeι]
          exact Set.mem_range_self z
        rwa [hsupp] at hmem
      obtain ⟨s, hs⟩ := hj
      have hνx : ν ((I₀.comap ν).subschemeι z) = C.marking j default := by
        calc ν ((I₀.comap ν).subschemeι z) = C.marking j s := hs.symm
          _ = C.marking j default :=
            congrArg (C.marking j) (Subsingleton.elim s default)
      have hdeg : fZ.residueDegree z = 1 :=
        Scheme.Hom.residueDegree_eq_one_of_isClosed fZ
          (Stacks.AlgebraicGeometry.isClosed_singleton_of_isFinite_of_subsingleton fZ z)
      have hlen : (Module.length (Z.presheaf.stalk z)
          (Z.presheaf.stalk z)).toNat = 1 := by
        set x := (I₀.comap ν).subschemeι z with hxdef
        have hI0stalk : (Scheme.IdealSheafData.stalkIdeal I₀) (C.marking j default) =
            RingHom.ker ((C.marking j).stalkMap default).hom := by
          rw [hI₀def, Scheme.IdealSheafData.stalkIdeal_prod]
          rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j) (fun k _ hk => ?_)]
          · exact (Scheme.Hom.ker_stalkMap_of_isClosedImmersion
              (C.marking j) default).symm
          · rw [Ideal.one_eq_top,
              Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support]
            show C.marking j default ∈ (((C.marking k).ker).support : Set C.total) → False
            rw [hsuppker k]
            intro hmrange
            obtain ⟨t, ht⟩ := hmrange
            have h1 : C.marking j default = C.marking k default := by
              calc C.marking j default = C.marking k t := ht.symm
                _ = C.marking k default :=
                  congrArg (C.marking k) (Subsingleton.elim t default)
            exact C.marking_apply_ne (Ne.symm hk) default h1
        have hJstalk : (Scheme.IdealSheafData.stalkIdeal (I₀.comap ν)) x =
            ((Scheme.IdealSheafData.stalkIdeal I₀) (ν x)).map (ν.stalkMap x).hom :=
          Scheme.IdealSheafData.stalkIdeal_comap I₀ ν x
        have hφbij := hstalkν j x hνx
        let eν : (C.total.presheaf.stalk (ν x)) ≃+*
            (g.normalization.presheaf.stalk x) :=
          RingEquiv.ofBijective (ν.stalkMap x).hom hφbij
        have hequot : (C.total.presheaf.stalk (ν x) ⧸
              (Scheme.IdealSheafData.stalkIdeal I₀) (ν x)) ≃+*
            (g.normalization.presheaf.stalk x ⧸
              (Scheme.IdealSheafData.stalkIdeal (I₀.comap ν)) x) :=
          Ideal.quotientEquiv _ _ eν (by rw [hJstalk]; congr 1)
        let eCongr : (C.total.presheaf.stalk (ν x)) ≃+*
            (C.total.presheaf.stalk (C.marking j default)) :=
          (C.total.presheaf.stalkCongr (Inseparable.of_eq hνx)).commRingCatIsoToRingEquiv
        have hmapCongr : Ideal.map (eCongr : _ →+* _)
              ((Scheme.IdealSheafData.stalkIdeal I₀) (ν x)) =
            (Scheme.IdealSheafData.stalkIdeal I₀) (C.marking j default) := by
          obtain ⟨U, hUaff, hmU, -⟩ :=
            TopologicalSpace.Opens.isBasis_iff_nbhd.mp C.total.isBasis_affineOpens
              (U := ⊤) (Set.mem_univ (C.marking j default))
          have hνxU : ν x ∈ U := by
            rw [hνx]
            exact hmU
          rw [I₀.stalkIdeal_eq_map ⟨U, hUaff⟩ (ν x) hνxU,
            I₀.stalkIdeal_eq_map ⟨U, hUaff⟩ (C.marking j default) hmU, Ideal.map_map]
          congr 1
          apply RingHom.ext
          intro s
          simp only [RingHom.comp_apply]
          exact AlgebraicGeometry.stalkCongr_germ hνx U hνxU s
        have hequot2 : (C.total.presheaf.stalk (ν x) ⧸
              (Scheme.IdealSheafData.stalkIdeal I₀) (ν x)) ≃+*
            (C.total.presheaf.stalk (C.marking j default) ⧸
              (Scheme.IdealSheafData.stalkIdeal I₀) (C.marking j default)) :=
          Ideal.quotientEquiv _ _ eCongr hmapCongr.symm
        have hmarkquot : (C.total.presheaf.stalk (C.marking j default) ⧸
              (Scheme.IdealSheafData.stalkIdeal I₀) (C.marking j default)) ≃+*
            ((Spec (.of K)).presheaf.stalk default) := by
          rw [hI0stalk]
          exact RingHom.quotientKerEquivOfSurjective
            ((C.marking j).stalkMap_surjective default)
        have hfield : IsField ((Spec (.of K)).presheaf.stalk default) :=
          Stacks.AlgebraicGeometry.isField_stalk_Spec_field K default
        let eZ : (Z.presheaf.stalk z) ≃+*
            ((Spec (.of K)).presheaf.stalk default) :=
          ((I₀.comap ν).stalkQuotientStalkIdealEquiv z).symm.trans
            (hequot.symm.trans (hequot2.trans hmarkquot))
        calc (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat
            = (Module.length ((Spec (.of K)).presheaf.stalk default)
                ((Spec (.of K)).presheaf.stalk default)).toNat :=
              congrArg ENat.toNat (RingEquiv.length_self_eq eZ)
          _ = 1 := by
              rw [Stacks.Chow.length_self_eq_one_of_isField hfield]
              rfl
      rw [hdeg, hlen, mul_one]
    have hsum : fZ.finrank (default : Spec (.of K)) = Nat.card Z := by
      rw [fZ.finrank_eq_finsum_residueDegree_mul_length default]
      rw [finsum_eq_sum_of_fintype]
      calc (∑ z : Z, fZ.residueDegree z *
              (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat)
          = ∑ _z : Z, 1 := Finset.sum_congr rfl fun z _ => hterm z
        _ = Nat.card Z := by simp [Nat.card_eq_fintype_card]
    have hcard : Nat.card Z =
        ({x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard) := by
      rw [← Nat.card_coe_set_eq]
      apply Nat.card_congr
      apply Equiv.ofBijective
        (fun z => (⟨(I₀.comap ν).subschemeι z, by
          have hmem : (I₀.comap ν).subschemeι z ∈
              (((I₀.comap ν).support) : Set g.normalization) := by
            rw [← (I₀.comap ν).range_subschemeι]
            exact Set.mem_range_self z
          rwa [hsupp] at hmem⟩ :
          {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}))
      constructor
      · intro z₁ z₂ hz
        have h2 : (I₀.comap ν).subschemeι z₁ =
            (I₀.comap ν).subschemeι z₂ :=
          congrArg (fun w : {x : g.normalization |
            ∃ j : Fin n, ν x ∈ Set.range (C.marking j)} => w.1) hz
        exact (I₀.comap ν).subschemeι.isClosedEmbedding.injective h2
      · intro x
        have hxmem : x.1 ∈ (((I₀.comap ν).support) : Set g.normalization) := by
          rw [hsupp]
          exact x.2
        rw [← (I₀.comap ν).range_subschemeι] at hxmem
        obtain ⟨z, hz⟩ := hxmem
        exact ⟨z, Subtype.ext hz⟩
    exact congrArg (fun t : ℕ => (t : ℤ)) (hsum.trans hcard)
  change InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback ν).obj hIeff.toInvertibleSheaf.dual) = _
  exact heuler.trans hfinrank

end HodgeAtoms

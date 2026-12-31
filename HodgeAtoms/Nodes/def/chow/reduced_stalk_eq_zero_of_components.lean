module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- On a reduced scheme, a stalk element that maps to zero in the function field of every
irreducible component passing through the point must be zero. -/
@[blueprint "chow_reduced_stalk_eq_zero_of_components"]
theorem reduced_stalk_eq_zero_of_components {V : Scheme.{u}} [AlgebraicGeometry.IsReduced V]
    (z : V) (x : V.presheaf.stalk z)
    (hx : ∀ (y : V) (w : cycleComponent V y),
      closure {y} ∈ irreducibleComponents V →
      ∀ h : cycleComponentι V y w = z,
        algebraMap ((cycleComponent V y).presheaf.stalk w)
          (cycleComponent V y).functionField
          (((cycleComponentι V y).stalkMap w).hom (h.symm ▸ x)) = 0) :
    x = 0 := by
  have hnil : x ∈ nilradical (V.presheaf.stalk z) := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    have : Q.IsPrime := hQ
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) bot_le
    refine hPQ ?_
    obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (X := V) (Opens.mem_top z)
    let U' : V.affineOpens := ⟨U, hU⟩
    let : Algebra Γ(V, U) (V.presheaf.stalk z) :=
      V.presheaf.algebra_section_stalk ⟨z, hzU⟩
    have : IsLocalization.AtPrime (V.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨z, hzU⟩
    let q : PrimeSpectrum Γ(V, U) := hU.primeIdealOf ⟨z, hzU⟩
    let p : Ideal Γ(V, U) := P.comap (algebraMap Γ(V, U) (V.presheaf.stalk z))
    have hPprime : P.IsPrime := hPmin.1.1
    have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
    have hp_disj : Disjoint (q.asIdeal.primeCompl : Set Γ(V, U)) (p : Set Γ(V, U)) := by
      rw [Set.disjoint_left]
      intro r hrq hrp
      have hu : IsUnit (algebraMap Γ(V, U) (V.presheaf.stalk z) r) :=
        IsLocalization.map_units (V.presheaf.stalk z) ⟨r, hrq⟩
      exact hPprime.ne_top (P.eq_top_of_isUnit_mem hrp hu)
    have hp_le_q : p ≤ q.asIdeal := by
      intro r hr
      by_contra hnq
      exact Set.disjoint_left.mp hp_disj hnq hr
    have hp_min : p ∈ minimalPrimes Γ(V, U) := by
      refine ⟨⟨hp_prime, bot_le⟩, ?_⟩
      rintro p' ⟨hp'prime, -⟩ hp'p
      have hp'_disj : Disjoint (q.asIdeal.primeCompl : Set Γ(V, U)) (p' : Set Γ(V, U)) :=
        hp_disj.mono_right hp'p
      let P' : Ideal (V.presheaf.stalk z) := p'.map (algebraMap Γ(V, U) (V.presheaf.stalk z))
      have hP'_prime : P'.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl _ p' hp'prime hp'_disj
      have hP'_le : P' ≤ P := Ideal.map_le_iff_le_comap.mpr hp'p
      have hP'_eq : P' = P := le_antisymm hP'_le (hPmin.2 ⟨hP'_prime, bot_le⟩ hP'_le)
      have hunder : Ideal.comap (algebraMap Γ(V, U) (V.presheaf.stalk z)) P' = p' :=
        IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl _ hp'prime hp'_disj
      rw [← hunder, hP'_eq]
    let pSpec : PrimeSpectrum Γ(V, U) := ⟨p, hp_prime⟩
    let y : V := hU.fromSpec pSpec
    have hyU : y ∈ U := by
      change y ∈ (U : Set V)
      rw [← hU.range_fromSpec]
      exact ⟨pSpec, rfl⟩
    have hyz : y ⤳ z := by
      have h1 : pSpec ⤳ q := (PrimeSpectrum.le_iff_specializes pSpec q).mp hp_le_q
      have h2 := h1.map hU.fromSpec.continuous
      simpa [y, q, hU.fromSpec_primeIdealOf] using h2
    have hy_comp : closure {y} ∈ irreducibleComponents V := by
      refine ⟨isIrreducible_singleton.closure, ?_⟩
      intro K hK hsub
      have hyK : y ∈ K := hsub (subset_closure rfl)
      let T : Set (PrimeSpectrum Γ(V, U)) := hU.fromSpec ⁻¹' K
      have hT_irred : IsIrreducible T := by
        refine ⟨⟨pSpec, hyK⟩, ?_⟩
        intro A B hA hB ⟨a, haT, haA⟩ ⟨b, hbT, hbB⟩
        have hAO : IsOpen (hU.fromSpec '' A) := hU.fromSpec.isOpenEmbedding.isOpenMap A hA
        have hBO : IsOpen (hU.fromSpec '' B) := hU.fromSpec.isOpenEmbedding.isOpenMap B hB
        obtain ⟨v, hvK, hvA, hvB⟩ := hK.2 (hU.fromSpec '' A) (hU.fromSpec '' B) hAO hBO
          ⟨hU.fromSpec a, haT, ⟨a, haA, rfl⟩⟩ ⟨hU.fromSpec b, hbT, ⟨b, hbB, rfl⟩⟩
        rcases hvA with ⟨a', ha'A, rfl⟩
        rcases hvB with ⟨b', hb'B, hEq⟩
        have hab : b' = a' := hU.fromSpec.isOpenEmbedding.injective hEq
        subst hab
        exact ⟨b', hvK, ha'A, hb'B⟩
      obtain ⟨r, hr⟩ := QuasiSober.sober hT_irred.closure isClosed_closure
      have hrp : r ⤳ pSpec := by
        rw [specializes_iff_mem_closure, hr]
        exact subset_closure hyK
      have hr_le : r.asIdeal ≤ p := (PrimeSpectrum.le_iff_specializes r pSpec).mpr hrp
      have hr_eq : r = pSpec :=
        PrimeSpectrum.ext (le_antisymm hr_le (hp_min.2 ⟨r.isPrime, bot_le⟩ hr_le))
      have hKU_sub : K ∩ (U : Set V) ⊆ closure {y} := by
        intro v ⟨hvK, hvU⟩
        rw [← hU.range_fromSpec] at hvU
        rcases hvU with ⟨t, rfl⟩
        have ht : t ∈ closure {pSpec} := by
          rw [← hr_eq, hr]
          exact subset_closure hvK
        have hpt : pSpec ⤳ t := specializes_iff_mem_closure.mpr ht
        exact specializes_iff_mem_closure.mp (hpt.map hU.fromSpec.continuous)
      have hK_sub : K ⊆ closure (K ∩ (U : Set V)) := by
        intro v hvK
        rw [mem_closure_iff]
        intro W hW hvW
        obtain ⟨u, huK, huW, huU⟩ := hK.2 W U hW U.2 ⟨v, hvK, hvW⟩ ⟨y, hyK, hyU⟩
        exact ⟨u, huW, huK, huU⟩
      exact hK_sub.trans ((closure_mono hKU_sub).trans (by rw [closure_closure]))
    have hz_range : z ∈ Set.range (cycleComponentι V y) := by
      rw [range_cycleComponentι]
      exact specializes_iff_mem_closure.mp hyz
    obtain ⟨w, hw⟩ := hz_range
    have hzero_ff := hx y w hy_comp hw
    have hinj : Function.Injective
        (algebraMap ((cycleComponent V y).presheaf.stalk w) (cycleComponent V y).functionField) :=
      IsFractionRing.injective ((cycleComponent V y).presheaf.stalk w)
        (cycleComponent V y).functionField
    have hzero_stalk : ((cycleComponentι V y).stalkMap w).hom (hw.symm ▸ x) = 0 :=
      hinj (by simpa using hzero_ff)
    have hker : (hw.symm ▸ x) ∈ RingHom.ker ((cycleComponentι V y).stalkMap w).hom :=
      hzero_stalk
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion] at hker
    have hker_eq : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (cycleComponentι V y).ker) z = P := by
      have hker_id : (cycleComponentι V y).ker =
          Scheme.IdealSheafData.vanishingIdeal (X := V) ⟨closure {y}, isClosed_closure⟩ :=
        Scheme.IdealSheafData.ker_subschemeι _
      rw [hker_id, Scheme.IdealSheafData.stalkIdeal_eq_map _ U' z hzU]
      have hpre : hU.fromSpec ⁻¹' closure {y} = PrimeSpectrum.zeroLocus (p : Set Γ(V, U)) := by
        ext (t : PrimeSpectrum Γ(V, U))
        change hU.fromSpec t ∈ closure {y} ↔ (p : Set Γ(V, U)) ⊆ (t.asIdeal : Set Γ(V, U))
        constructor
        · intro ht
          have h1 : hU.fromSpec pSpec ⤳ hU.fromSpec t := specializes_iff_mem_closure.mpr ht
          have h2 : pSpec ⤳ t := hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp h1
          exact (PrimeSpectrum.le_iff_specializes pSpec t).mpr h2
        · intro ht
          have h1 : pSpec ⤳ t := (PrimeSpectrum.le_iff_specializes pSpec t).mp ht
          exact specializes_iff_mem_closure.mp (h1.map hU.fromSpec.continuous)
      have hideal : (Scheme.IdealSheafData.vanishingIdeal
          (X := V) ⟨closure {y}, isClosed_closure⟩).ideal U' = p :=
        (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
          (by rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hp_prime.radical])
      rw [hideal]
      refine le_antisymm Ideal.map_comap_le ?_
      intro s hs
      obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl s
      dsimp only at hs ⊢
      have hcm : algebraMap Γ(V, U) (V.presheaf.stalk z) c ∈ P := by
        have h1 : algebraMap Γ(V, U) (V.presheaf.stalk z) (m : Γ(V, U)) *
            IsLocalization.mk' (V.presheaf.stalk z) c m =
            algebraMap Γ(V, U) (V.presheaf.stalk z) c :=
          IsLocalization.mk'_spec' _ c m
        rw [← h1]
        exact P.mul_mem_left _ hs
      have h2 : IsLocalization.mk' (V.presheaf.stalk z) c m =
          IsLocalization.mk' (V.presheaf.stalk z) 1 m *
            algebraMap Γ(V, U) (V.presheaf.stalk z) c := by
        rw [← IsLocalization.mk'_one (M := q.asIdeal.primeCompl) _ c,
          ← IsLocalization.mk'_mul, one_mul, mul_one]
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hcm)
    have hmem_z : x ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (cycleComponentι V y).ker) z := by
      have htrans : ∀ {z' : V} (hz' : z' = z),
          (hz'.symm ▸ x) ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (cycleComponentι V y).ker) z' →
          x ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (cycleComponentι V y).ker) z := by
        rintro _ rfl h
        exact h
      exact htrans hw hker
    rwa [hker_eq] at hmem_z
  exact IsNilpotent.eq_zero hnil

end HodgeAtoms.Stack

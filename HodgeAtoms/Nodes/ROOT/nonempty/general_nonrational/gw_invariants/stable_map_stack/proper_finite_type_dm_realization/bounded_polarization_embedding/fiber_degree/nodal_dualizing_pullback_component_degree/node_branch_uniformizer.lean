module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dvr_uniformizer_of_fractions
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

public section

open IsLocalRing MvPolynomial

namespace HodgeAtoms

/-- On a branch of a node one coordinate vanishes and the other is a uniformizer. Here `E` is an
étale chart over the plane, `φ` restricts functions to a discrete valuation ring `S` on which
`u v = 0`, the closed point lies over the origin, the generic point does not lie over the same
point of `E`, and every element of `S` is a fraction of restricted functions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_branch_uniformizer"]
theorem irreducible_coordinate_of_node_branch {K E S : Type*} [Field K] [CommRing E]
    [Algebra (MvPolynomial (Fin 2) K) E] [Algebra.Etale (MvPolynomial (Fin 2) K) E]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (φ : E →+* S)
    (h0 : φ (algebraMap (MvPolynomial (Fin 2) K) E (X 0 * X 1)) = 0)
    (hX : ∀ j : Fin 2, φ (algebraMap (MvPolynomial (Fin 2) K) E (X j)) ∈ maximalIdeal S)
    (hker : RingHom.ker φ ≠ (maximalIdeal S).comap φ)
    (hfrac : ∀ s : S, ∃ a b : E, φ b ≠ 0 ∧ s * φ b = φ a) :
    (φ (algebraMap (MvPolynomial (Fin 2) K) E (X 1)) = 0 ∧
        Irreducible (φ (algebraMap (MvPolynomial (Fin 2) K) E (X 0)))) ∨
      (φ (algebraMap (MvPolynomial (Fin 2) K) E (X 0)) = 0 ∧
        Irreducible (φ (algebraMap (MvPolynomial (Fin 2) K) E (X 1)))) := by
  let P := MvPolynomial (Fin 2) K
  let w : Ideal E := (maximalIdeal S).comap φ
  have hw : w.IsPrime := Ideal.comap_isPrime φ _
  let p : Ideal P := w.comap (algebraMap P E)
  have hp : p.IsPrime := Ideal.comap_isPrime (algebraMap P E) w
  have hpvars : p = Ideal.span {X 0, X 1} := by
    rw [← idealOfVars_fin_two K]
    refine ((isMaximal_idealOfVars (Fin 2) K).eq_of_le hp.ne_top ?_).symm
    rw [idealOfVars_fin_two, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact hX 0
    · exact hX 1
  have hNoeth : IsNoetherianRing E := Algebra.FiniteType.isNoetherianRing P E
  let Ew := Localization.AtPrime w
  letI : Algebra (Localization.AtPrime p) Ew :=
    (Localization.localRingHom p w (algebraMap P E) rfl).toAlgebra
  have : IsScalarTower P (Localization.AtPrime p) Ew := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [RingHom.algebraMap_toAlgebra, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply P E Ew x
  have : w.LiesOver p := ⟨rfl⟩
  have hmax : maximalIdeal Ew =
      Ideal.span {algebraMap E Ew (algebraMap P E (X 0)), algebraMap E Ew (algebraMap P E (X 1))} := by
    rw [← Algebra.IsUnramifiedAt.map_eq P p w, hpvars, Ideal.map_span, Set.image_pair,
      IsScalarTower.algebraMap_apply P E Ew, IsScalarTower.algebraMap_apply P E Ew]
  have hunit : ∀ y : w.primeCompl, IsUnit (φ y) := fun y => by
    by_contra h
    exact y.2 ((mem_maximalIdeal _).mpr h)
  let ψ : Ew →+* S := IsLocalization.lift hunit
  have hψ : ∀ x : E, ψ (algebraMap E Ew x) = φ x := fun x => IsLocalization.lift_eq hunit x
  have hkprime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let R := Ew ⧸ RingHom.ker ψ
  let g : R →+* S := RingHom.kerLift ψ
  have hg : Function.Injective g := RingHom.kerLift_injective ψ
  have : IsLocalRing R := .of_surjective' (Ideal.Quotient.mk (RingHom.ker ψ))
    Ideal.Quotient.mk_surjective
  let q : E → R := fun x => Ideal.Quotient.mk (RingHom.ker ψ) (algebraMap E Ew x)
  have hq : ∀ x, g (q x) = φ x := hψ
  have hTFAE : ∀ (A : Type _) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A],
      ¬ IsField A → (maximalIdeal A).IsPrincipal → IsDiscreteValuationRing A :=
    fun A _ _ _ _ h hp => ((IsDiscreteValuationRing.TFAE A h).out 5 1).mp hp
  -- the coordinate that does not vanish generates the maximal ideal of the image
  have key : ∀ s t : E, maximalIdeal Ew = Ideal.span {algebraMap E Ew s, algebraMap E Ew t} →
      φ s = 0 → φ t ∈ maximalIdeal S → Irreducible (φ t) := by
    intro s t hst hs ht
    have ht0 : φ t ≠ 0 := by
      intro ht0
      refine hker (le_antisymm (fun x hx => ?_) (fun x hx => ?_))
      · rw [Ideal.mem_comap, (RingHom.mem_ker).mp hx]
        exact zero_mem _
      · have hx' : algebraMap E Ew x ∈ maximalIdeal Ew :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff Ew w x).mpr hx
        rw [hst, Ideal.mem_span_pair] at hx'
        obtain ⟨a, b, hab⟩ := hx'
        have h := congrArg ψ hab
        rw [map_add, map_mul, map_mul, hψ, hψ, hψ, hs, ht0, mul_zero, mul_zero, add_zero] at h
        exact RingHom.mem_ker.mpr h.symm
    have hqs : q s = 0 := hg (by rw [hq, hs, map_zero])
    have hqt : q t ≠ 0 := fun h => ht0 (by rw [← hq, h, map_zero])
    have hmaxR : maximalIdeal R = Ideal.span {q t} := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a ∈ maximalIdeal Ew := by
          rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
          exact fun h => hx (h.map _)
        rw [hst, Ideal.mem_span_pair] at ha
        obtain ⟨c, e, rfl⟩ := ha
        rw [map_add, map_mul, map_mul]
        refine Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk _ e, ?_⟩
        have hqs' : Ideal.Quotient.mk (RingHom.ker ψ) (algebraMap E Ew s) = 0 := hqs
        rw [hqs', mul_zero, zero_add]
      · rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal, mem_nonunits_iff]
        intro h
        have h' := h.map g
        rw [hq] at h'
        exact (mem_maximalIdeal _).mp ht h'
    have hirr : Irreducible (q t) :=
      IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (q t) hqt hmaxR
    have hfield : ¬ IsField R := by
      rw [isField_iff_maximalIdeal_eq, hmaxR, Ideal.span_singleton_eq_bot]
      exact hqt
    have hdvr : IsDiscreteValuationRing R := hTFAE R hfield ⟨⟨q t, hmaxR⟩⟩
    have h := irreducible_map_of_dvr_of_fractions g hg (fun x => by
      obtain ⟨a, b, hb, hab⟩ := hfrac x
      exact ⟨q a, q b, by rwa [hq], by rw [hq, hq, hab]⟩) hirr
    rwa [hq] at h
  rw [map_mul, map_mul] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inr ⟨h, key _ _ hmax h (hX 1)⟩
  · exact Or.inl ⟨h, key _ _ (by rw [hmax, Set.pair_comm]) h (hX 0)⟩

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Contraction.ClassifyingIsIso
import Mathlib.Tactic.Ring

public section
open IsLocalRing
namespace HodgeAtoms

/-- In a Noetherian local branch with a Cartier section, every prime of
the base extends to a prime missing the section parameter. -/
theorem bigJFixed_section_prime {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalRing A] [IsNoetherianRing A] (ρ : A →ₐ[R] R) (x : A)
    (hx : IsRegular x) (hk : RingHom.ker ρ.toRingHom = Ideal.span {x})
    (p : Ideal R) [p.IsPrime] :
    (p.map (algebraMap R A)).IsPrime ∧ x ∉ p.map (algebraMap R A) := by
  let f := algebraMap R A
  let I := p.map f
  let J := p.comap ρ.toRingHom
  have sec (a : R) : ρ (f a) = a := ρ.commutes a
  have ker (a : A) : ∃ b, a - f (ρ a) = x * b := by
    apply Ideal.mem_span_singleton.mp
    rw [← hk, RingHom.mem_ker]
    change ρ (a - f (ρ a)) = 0
    rw [map_sub, sec, sub_self]
  have hle : I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ρ (f a) ∈ p
    rwa [sec]
  have pr : J.IsPrime := Ideal.comap_isPrime _ _
  have hI : I ≠ ⊤ := fun e => pr.ne_top (top_unique (e ▸ hle))
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have div (a : A) (ha : a ∈ I) : ∃ b ∈ I, a - f (ρ a) = x * b := by
    change a ∈ Ideal.span (f '' (p : Set R)) at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r, _, rfl⟩ := ha
      exact ⟨0, I.zero_mem, by rw [sec, sub_self, mul_zero]⟩
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c,hc,ec⟩ := ha
      obtain ⟨d,hd,ed⟩ := hb
      refine ⟨c+d, I.add_mem hc hd, ?_⟩
      rw [map_add, map_add, mul_add, ← ec, ← ed]
      ring
    | smul a b hb ih =>
      obtain ⟨c,hc,ec⟩ := ih
      obtain ⟨d,ed⟩ := ker a
      refine ⟨d*b + f (ρ a)*c, I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ hc), ?_⟩
      rw [smul_eq_mul, map_mul, map_mul, mul_add, ← mul_assoc, ← ed,
        mul_left_comm x, ← ec]
      ring
  have hzero : ρ x = 0 := by
    change x ∈ RingHom.ker ρ.toRingHom
    rw [hk]; exact Ideal.subset_span rfl
  have reg : IsRegular (Ideal.Quotient.mk I x) := by
    rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro a h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨c,hc,e⟩ := div _ h
    rw [map_mul, hzero, mul_zero, map_zero, sub_zero, mul_comm b] at e
    rw [Ideal.Quotient.eq_zero_iff_mem, hx.1 e]
    exact hc
  have hxJ : x ∈ J := show ρ x ∈ p by rw [hzero]; exact p.zero_mem
  have eq : J = I ⊔ Ideal.span {x} := by
    refine le_antisymm (fun a ha => ?_) (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hxJ))
    obtain ⟨b, hb⟩ := ker a
    exact Submodule.mem_sup.mpr ⟨f (ρ a), Ideal.mem_map_of_mem f (show ρ a ∈ p from ha),
      _, Ideal.mem_span_singleton.mpr ⟨b, hb⟩, add_sub_cancel _ _⟩
  have prime : (Ideal.span {Ideal.Quotient.mk I x}).IsPrime := by
    have h := Ideal.isPrime_map_quotientMk_of_isPrime hle
    rwa [eq, Ideal.map_sup, Ideal.map_mk_eq_bot_of_le le_rfl, bot_sup_eq,
      Ideal.map_span, Set.image_singleton] at h
  have hdom : IsDomain (A ⧸ I) := Stacks.IsLocalRing.isDomain_of_isDomain_quotient_span_singleton
    reg (le_maximalIdeal prime.ne_top (Ideal.subset_span rfl))
    ((Ideal.Quotient.isDomain_iff_prime _).mpr prime)
  exact ⟨(Ideal.Quotient.isDomain_iff_prime I).mp hdom, fun h =>
    reg.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

/-- A punctured local branch along a Cartier section is connected. Its points
are joined by specialization chains through the generic point of the closed fibre. -/
theorem bigJFixed_branch_connected {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A] (ρ : A →ₐ[R] R) (x : A)
    (hx : IsRegular x) (hk : RingHom.ker ρ.toRingHom = Ideal.span {x}) :
    IsConnected (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum A)) := by
  let D := (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum A))
  let m : PrimeSpectrum A := ⟨_, (bigJFixed_section_prime ρ x hx hk (maximalIdeal R)).1⟩
  have hm : m ∈ D := (bigJFixed_section_prime ρ x hx hk (maximalIdeal R)).2
  have link (a : PrimeSpectrum A) : ∃ b ∈ D, b ⤳ a ∧ b ⤳ m := by
    let p := a.asIdeal.comap (algebraMap R A)
    have : p.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨pr,hn⟩ := bigJFixed_section_prime ρ x hx hk p
    refine ⟨⟨_, pr⟩, hn, (PrimeSpectrum.le_iff_specializes _ _).mp ?_,
      (PrimeSpectrum.le_iff_specializes _ _).mp ?_⟩
    · exact Ideal.map_comap_le
    · exact Ideal.map_mono (le_maximalIdeal (show p ≠ ⊤ from this.ne_top))
  refine ⟨⟨m, hm⟩, ?_⟩
  intro U V hu hv cov hU hV
  obtain ⟨u, _, uu⟩ := hU
  obtain ⟨v, _, vv⟩ := hV
  rcases cov hm with h|h
  · obtain ⟨b, hb, bv, bm⟩ := link v
    exact ⟨b,hb,bm.mem_open hu h,bv.mem_open hv vv⟩
  · obtain ⟨b, hb, bu, bm⟩ := link u
    exact ⟨b,hb,bu.mem_open hu uu,bm.mem_open hv h⟩

end HodgeAtoms

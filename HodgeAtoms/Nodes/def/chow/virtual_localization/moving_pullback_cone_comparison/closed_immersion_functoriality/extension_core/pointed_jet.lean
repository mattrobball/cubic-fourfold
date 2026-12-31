module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_jet
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_ideals

public section
namespace HodgeAtoms.Stack

/-- A comparison on the first infinitesimal neighbourhood matching both ideals lifts to an ambient comparison matching both centres after shrinking. -/
theorem coneSpecialization_pointedJet {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R] [IsNoetherianRing A]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R)
    (u : R →ₐ[k] (A ⧸ I ^ 2))
    (hi : U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)))
    (hj : V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2))) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra A S) (_ : Algebra.Etale A S),
      let f := algebraMap A S
      let K := (I.map f) ^ 2
      Function.Bijective (Ideal.quotientMap ((I ^ 2).map f) f Ideal.le_comap_map) ∧
      ∃ (g : R →+* S) (r : S), r - 1 ∈ I.map f ∧
        g.comp (algebraMap k R) = f.comp (algebraMap k A) ∧
        (∀ (x : R) (a : A), u x = Ideal.Quotient.mk (I ^ 2) a → g x - f a ∈ K) ∧
        (∀ {B : Type} [CommRing B] (p : S →+* B), IsUnit (p r) →
          I.map (p.comp f) = U.map (p.comp g) ∧ J.map (p.comp f) = V.map (p.comp g)) := by
  obtain ⟨S, c, a, et, bij, g, hg, e⟩ := coneSpecialization_liftJet (I ^ 2) u
  have := Algebra.FiniteType.isNoetherianRing A S
  let f := algebraMap A S
  let K := (I ^ 2).map f
  let q := Ideal.quotientMap K f (Ideal.le_comap_map (I := I ^ 2))
  let p := Ideal.Quotient.mk K
  have eq : p.comp g = q.comp u.toRingHom := by
    ext x
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u x)
    change p (g x) = q (u x)
    rw [← hb]
    exact sub_eq_zero.mp (by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (e x b hb.symm)
      rw [map_sub] at h
      exact h)
  have aux (W : Ideal R) (L : Ideal A) (hl : I ≤ L)
      (h : W.map u.toRingHom = L.map (Ideal.Quotient.mk (I ^ 2))) :
      W.map g ⊔ (I.map f) ^ 2 = L.map f := by
    have hq : q.comp (Ideal.Quotient.mk (I ^ 2)) = p.comp f := rfl
    have hh : (W.map g).map p = (L.map f).map p := by
      rw [Ideal.map_map, eq, ← Ideal.map_map, h, Ideal.map_map, hq, Ideal.map_map]
    have hm := congrArg (Ideal.comap p) hh
    rw [Ideal.comap_map_of_surjective p Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective p Ideal.Quotient.mk_surjective] at hm
    have hk : Ideal.comap p ⊥ = K := Ideal.mk_ker
    have sub : K ≤ L.map f := Ideal.map_mono ((Ideal.pow_le_self (by decide : 2 ≠ 0)).trans hl)
    rw [hk, sup_eq_left.mpr sub] at hm
    rw [← Ideal.map_pow]
    exact hm
  obtain ⟨r, hr, h⟩ := coneSpecialization_shrinkIdeals (I.map f) (J.map f) _ _
    (Ideal.map_mono le) (aux U I le_rfl hi) (aux V J le hj)
  refine ⟨S, c, a, et, bij, g, r, hr, hg, ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact e
  · intro B _ p hp
    simpa only [Ideal.map_map] using h p hp

end HodgeAtoms.Stack

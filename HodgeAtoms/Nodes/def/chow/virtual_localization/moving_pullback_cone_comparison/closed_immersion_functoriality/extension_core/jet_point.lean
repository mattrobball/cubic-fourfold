module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap

public section
namespace HodgeAtoms.Stack

/-- A point of the closed centre lifts over an étale neighbourhood isomorphic modulo the square, with all functions congruent to one still equal to one at the lift. -/
theorem coneSpecialization_jetPoint {A S L : Type} [CommRing A] [CommRing S] [CommRing L]
    (I : Ideal A) (f : A →+* S)
    (bij : Function.Bijective (Ideal.quotientMap ((I ^ 2).map f) f Ideal.le_comap_map))
    (y : A →+* L) (hy : I ≤ RingHom.ker y) :
    ∃ z : S →+* L, z.comp f = y ∧ ∀ r, r - 1 ∈ I.map f → z r = 1 := by
  let q := Ideal.quotientMap ((I ^ 2).map f) f Ideal.le_comap_map
  let e := RingEquiv.ofBijective q bij
  let v := Ideal.Quotient.lift (I ^ 2) y ((Ideal.pow_le_self (by decide : 2 ≠ 0)).trans hy)
  let z := v.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk ((I ^ 2).map f)))
  have ez : z.comp f = y := by
    ext a
    change v (e.symm (e (Ideal.Quotient.mk (I ^ 2) a))) = y a
    rw [e.symm_apply_apply]
    rfl
  refine ⟨z, ez, ?_⟩
  have h : I.map f ≤ RingHom.ker z := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change z (f a) = 0
    exact (DFunLike.congr_fun ez a).trans (hy ha)
  intro r hr
  have hh := RingHom.mem_ker.mp (h hr)
  rwa [map_sub, map_one, sub_eq_zero] at hh

end HodgeAtoms.Stack

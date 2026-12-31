module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Prod

public section
namespace HodgeAtoms

/-- A paired inverse stays inside a subring when both components differ
from paired units by commuting nilpotents. The units may be different. -/
theorem bigJFixed_pair_unit {R S : Type*} [Ring R] [Ring S] (A : Subring (R × S))
    (a : Rˣ) (b : Sˣ) (r : R) (s : S)
    (hab : ((a : R), (b : S)) ∈ A) (hinv : (↑a⁻¹, ↑b⁻¹) ∈ A) (hrs : (r, s) ∈ A)
    (hr : IsNilpotent (r - (a : R))) (hs : IsNilpotent (s - (b : S)))
    (cr : Commute r (a : R)) (cs : Commute s (b : S)) :
    ∃ (x : Rˣ) (y : Sˣ), ↑x = r ∧ ↑y = s ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  let e : A := ⟨_, hrs⟩
  let u : Aˣ := ⟨⟨_, hab⟩, ⟨_, hinv⟩,
    Subtype.ext (Prod.ext a.val_inv b.val_inv), Subtype.ext (Prod.ext a.inv_val b.inv_val)⟩
  have nil : IsNilpotent (e - (u : A)) := by
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    refine ⟨i+j, Subtype.ext ?_⟩
    change A.subtype ((e - (u : A)) ^ (i+j)) = 0
    rw [map_pow]
    apply Prod.ext
    · rw [Prod.pow_fst]
      exact pow_eq_zero_of_le (Nat.le_add_right i j) hi
    · rw [Prod.pow_snd]
      exact pow_eq_zero_of_le (Nat.le_add_left j i) hj
  have hc : Commute e (u : A) := Subtype.ext (Prod.ext cr.eq cs.eq)
  have he : IsUnit e := by
    have h := nil.isUnit_add_right_of_commute u.isUnit (hc.sub_left (Commute.refl _))
    rwa [sub_add_cancel] at h
  let x := Units.map ((RingHom.fst _ _).comp A.subtype).toMonoidHom he.unit
  let y := Units.map ((RingHom.snd _ _).comp A.subtype).toMonoidHom he.unit
  exact ⟨x, y, rfl, rfl, (↑he.unit⁻¹ : A).property⟩

end HodgeAtoms

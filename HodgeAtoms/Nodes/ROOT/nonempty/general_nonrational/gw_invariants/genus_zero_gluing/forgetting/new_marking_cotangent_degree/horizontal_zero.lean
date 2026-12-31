module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import Mathlib.Algebra.GroupWithZero.Associated

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- A zero of a section not identically zero on a prime fibre admits a generization
outside that fibre. If the stalk is a domain this generization and the specified
point on the fibre have a common generization. -/
@[blueprint "HodgeAtoms.Stack.existsHorizontalZero"]
theorem existsHorizontalZero {X : Scheme.{u}} {U : X.Opens} {y e : X}
    (hy : y ∈ U) [IsDomain (X.presheaf.stalk y)] (b h : Γ(X, U))
    (hb : Prime (X.presheaf.germ U y hy b))
    (hey : e ⤳ y) (heb : e ∉ X.basicOpen b) (heh : e ∈ X.basicOpen h)
    (hyh : y ∉ X.basicOpen h) :
    ∃ δ ξ : X, δ ⤳ y ∧ δ ∈ X.basicOpen b ∧ δ ∉ X.basicOpen h ∧ ξ ⤳ δ ∧ ξ ⤳ e := by
  classical
  let R := X.presheaf.stalk y
  let B : R := X.presheaf.germ U y hy b
  let H : R := X.presheaf.germ U y hy h
  have hrange : e ∈ Set.range (X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact hey
  obtain ⟨p, rfl⟩ := hrange
  have hB : B ∈ p.asIdeal := by
    exact not_not.mp (mt (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff
      hy b p).mpr heb)
  have hH : H ∉ p.asIdeal :=
    (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff hy h p).mp heh
  have hn : B ∉ (Ideal.span {H} : Ideal R).radical := by
    rintro ⟨n, hn⟩
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow hb n).mp (Ideal.mem_span_singleton.mp hn)
    cases i with
    | zero =>
      rw [pow_zero] at hi
      exact hyh ((X.mem_basicOpen h y hy).mpr (hi.symm.isUnit isUnit_one))
    | succ i =>
      exact hH (Ideal.mem_of_dvd _ ((dvd_pow_self B (Nat.succ_ne_zero i)).trans hi.symm.dvd) hB)
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨I, ⟨hI, hp⟩, hBI⟩ := hn
  let q : Spec R := ⟨I, hp⟩
  let η := genericPoint (Spec R)
  refine ⟨X.fromSpecStalk y q, X.fromSpecStalk y η, ?_,
    (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff hy b q).mpr hBI,
    ?_, (genericPoint_specializes q).map (X.fromSpecStalk y).continuous,
    (genericPoint_specializes p).map (X.fromSpecStalk y).continuous⟩
  · exact ((IsLocalRing.specializes_closedPoint q).map (X.fromSpecStalk y).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  · intro he
    exact (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff hy h q).mp he
      (hI (Ideal.subset_span (Set.mem_singleton _)))

end HodgeAtoms.Stack

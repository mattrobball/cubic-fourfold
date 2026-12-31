module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Pi

public section


namespace HodgeAtoms.Stack

universe u

/-- The difference of the two coordinates identifies the quotient by the
diagonal class in the nodal presentation with the ring of the section. -/
theorem nodeRelation_residueEquiv {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y a b : R) (e : M ≃ₗ[R] (Fin 2 → R) ⧸
      Submodule.span R {(![y,b] : Fin 2 → R), (![a,x] : Fin 2 → R)})
    (d : M) (hd : e d = Submodule.Quotient.mk (![1,1] : Fin 2 → R)) :
    Nonempty ((M ⧸ Submodule.span R {d}) ≃ₗ[R] R ⧸ Ideal.span {x - a, y - b}) := by
  let P := Submodule.span R {(![y,b] : Fin 2 → R), (![a,x] : Fin 2 → R)}
  let I : Ideal R := Ideal.span {x - a, y - b}
  let D : (Fin 2 → R) →ₗ[R] R := LinearMap.proj (R := R) (φ := fun _ : Fin 2 => R) 0 - LinearMap.proj (R := R) (φ := fun _ : Fin 2 => R) 1
  have hD : P.map D = I := by
    unfold P
    rw [Submodule.map_span, Set.image_pair]
    change Ideal.span {y - b, a - x} = Ideal.span {x - a, y - b}
    rw [← neg_sub x a, Ideal.span_pair_neg, Ideal.span_pair_comm]
  let q := P.mapQ I D (Submodule.map_le_iff_le_comap.mp hD.le)
  let p := q.comp e.toLinearMap
  have hs : Function.Surjective p := by
    intro z
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I z
    obtain ⟨m, hm⟩ := e.surjective (Submodule.Quotient.mk (![r,0] : Fin 2 → R))
    refine ⟨m, ?_⟩
    change q (e m) = _
    rw [hm, Submodule.mapQ_apply]
    change Submodule.Quotient.mk (p := I) (r - 0) = _
    rw [sub_zero]
  have hk : LinearMap.ker p = Submodule.span R {d} := by
    ext m
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change q (e m) = 0 ↔ _
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective P (e m)
    rw [← hv, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, ← hD,
      Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, he⟩
      have hz : (v - w) 0 = (v - w) 1 := by
        apply sub_eq_zero.mp
        change D (v - w) = 0
        rw [map_sub, he, sub_self]
      have hvw : (v - w) 0 • (![1,1] : Fin 2 → R) = v - w := by
        funext i
        fin_cases i <;> simp [hz]
      refine ⟨(v - w) 0, e.injective ?_⟩
      rw [map_smul, hd, ← hv, ← Submodule.Quotient.mk_smul, hvw,
        Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero P).mpr hw, sub_zero]
    · rintro ⟨r, rfl⟩
      rw [map_smul, hd, ← Submodule.Quotient.mk_smul] at hv
      have hw := (Submodule.Quotient.eq P).mp hv
      refine ⟨_, hw, ?_⟩
      rw [map_sub, map_smul, show D (![1,1] : Fin 2 → R) = 0 from sub_self (1 : R),
        smul_zero, sub_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (p.quotKerEquivOfSurjective hs)⟩

end HodgeAtoms.Stack

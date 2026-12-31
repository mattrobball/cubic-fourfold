module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Kaehler.Polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.polynomial_one_zero

public section

open Polynomial KaehlerDifferential

namespace HodgeAtoms.Stack

/-- In a local family with a rational coordinate on the special fibre, a function
restricting to a nonconstant polynomial with a single root generates relative
differentials away from that root. -/
@[blueprint "HodgeAtoms.Stack.oneRootFibreDifferential"]
theorem oneRootFibreDifferential {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsLocalRing R] [Module.Finite R (KaehlerDifferential A R)]
    (i : ℂ →+* A) (ε : R →+* ℂ) [IsLocalHom ε]
    (hi : (ε.comp (algebraMap A R)).comp i = RingHom.id ℂ)
    (b : A) (hb : algebraMap A R b ∈ IsLocalRing.maximalIdeal R)
    (y h : R)
    (hchart : ∀ s : R, ∃ (P Q : Polynomial A) (t : R), IsUnit (aeval y Q) ∧
      aeval y Q * s = aeval y P + algebraMap A R b * t)
    (q : Polynomial ℂ) (a : ℂ) (hq : 0 < q.natDegree)
    (hz : ∀ z : ℂ, q.eval z = 0 → z = a) (hne : ε y ≠ a)
    (hh : ∃ t : R, h = aeval y (q.map i) + algebraMap A R b * t) :
    ∀ s : R, ∃ c : R, D A R s = c • D A R h := by
  let M := KaehlerDifferential A R
  let N := Submodule.span R ({D A R h} : Set M)
  let J := IsLocalRing.maximalIdeal R
  let W := N ⊔ J • (⊤ : Submodule R M)
  have hvert (t : R) : D A R (algebraMap A R b * t) ∈ W := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    exact (le_sup_right : J • (⊤ : Submodule R M) ≤ W)
      (Submodule.smul_mem_smul hb (Submodule.mem_top : D A R t ∈ (⊤ : Submodule R M)))
  have hu : IsUnit (aeval y (derivative (q.map i))) := by
    apply isUnit_of_map_unit ε
    rw [derivative_map, aeval_def, hom_eval₂, eval₂_map, hi, eval₂_id]
    exact isUnit_iff_ne_zero.mpr (derivative_eval_ne_zero q a (ε y) hq hz hne)
  have hy : D A R y ∈ W := by
    obtain ⟨t, ht⟩ := hh
    have hm : D A R h ∈ W := (le_sup_left : N ≤ W) (Submodule.subset_span (Set.mem_singleton _))
    rw [ht, map_add, Derivation.map_aeval] at hm
    exact (W.smul_mem_iff_of_isUnit hu).mp ((W.add_mem_iff_left (hvert t)).mp hm)
  have htop : (⊤ : Submodule R M) ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := J) Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm.le ?_
    change (⊤ : Submodule R (KaehlerDifferential A R)) ≤ W
    rw [← span_range_derivation A R, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨P, Q, t, hQ, he⟩ := hchart s
    have hd := congrArg (D A R) he
    rw [Derivation.leibniz, map_add, Derivation.map_aeval, Derivation.map_aeval] at hd
    apply (W.smul_mem_iff_of_isUnit hQ).mp
    apply (W.add_mem_iff_left (W.smul_mem s (W.smul_mem (aeval y (derivative Q)) hy))).mp
    rw [hd]
    exact W.add_mem (W.smul_mem _ hy) (hvert t)
  intro s
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop (Submodule.mem_top (x := D A R s)))
  exact ⟨c, hc.symm⟩

end HodgeAtoms.Stack

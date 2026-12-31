module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricEvaluationSections

public section

open AlgebraicGeometry CategoryTheory Polynomial

namespace HodgeAtoms.Stack

/-- A section whose pullback to the affine line has exactly one vanishing point
is represented on every chart stalk by a polynomial with exactly one root. -/
@[blueprint "HodgeAtoms.Stack.polynomialChartSingleZero"]
theorem polynomialChartSingleZero {K : Type u} [Field K] [IsAlgClosed K]
    {Z : Scheme.{u}} (j : Spec (.of K[X]) ⟶ Z)
    {W : Z.Opens} (hw : ⊤ ≤ j ⁻¹ᵁ W) (h : Γ(Z, W))
    (hz : ∃! t : Spec (.of K[X]), j t ∉ Z.basicOpen h) :
    ∃ (q : K[X]) (a : K), (∀ z : K, q.eval z = 0 ↔ z = a) ∧
      ∀ t : Spec (.of K[X]), (j.stalkMap t).hom (Z.presheaf.germ W (j t) (hw trivial) h) =
        (Spec (.of K[X])).presheaf.germ ⊤ t trivial ((Scheme.ΓSpecIso (.of K[X])).inv q) := by
  let s := j.appLE W ⊤ hw h
  let q : K[X] := (Scheme.ΓSpecIso (.of K[X])).hom s
  have hzq (t : Spec (.of K[X])) : j t ∉ Z.basicOpen h ↔ q ∈ t.asIdeal := by
    have he : j t ∈ Z.basicOpen h ↔ t ∈ (Spec (.of K[X])).basicOpen s := by
      rw [show s = j.appLE W ⊤ hw h from rfl, Scheme.basicOpen_appLE]
      exact ⟨fun ht ↦ ⟨trivial, ht⟩, fun ht ↦ ht.2⟩
    rw [he, basicOpen_eq_of_affine']
    exact not_not
  obtain ⟨t, ht, ht'⟩ := hz
  have hn : q.degree ≠ 0 := fun e ↦ t.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ ((hzq t).mp ht) (isUnit_iff_degree_eq_zero.mpr e))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hn
  refine ⟨q, a, ?_, ?_⟩
  · have eq (z : K) (he : q.eval z = 0) : RingHom.ker (evalRingHom z) = t.asIdeal := by
      let y : Spec (.of K[X]) := ⟨RingHom.ker (evalRingHom z), RingHom.ker_isPrime _⟩
      exact congrArg PrimeSpectrum.asIdeal (ht' y ((hzq y).mpr (RingHom.mem_ker.mpr he)))
    intro z
    refine ⟨fun he ↦ ?_, fun hza ↦ hza.symm ▸ ha⟩
    have hm : X - C a ∈ RingHom.ker (evalRingHom z) := by
      rw [eq z he, ← eq a ha, RingHom.mem_ker]
      simp
    rw [RingHom.mem_ker] at hm
    simpa [sub_eq_zero] using hm
  · intro y
    have he : (Scheme.ΓSpecIso (.of K[X])).inv q = s :=
      Iso.hom_inv_id_apply (Scheme.ΓSpecIso _) _
    rw [he]
    exact Stacks.AlgebraicGeometry.germ_stalkMap_appLE_apply j hw trivial h

end HodgeAtoms.Stack

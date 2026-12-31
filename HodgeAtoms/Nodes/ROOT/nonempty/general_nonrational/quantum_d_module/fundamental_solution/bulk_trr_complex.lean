module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import Mathlib.Algebra.Order.Antidiag.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_split_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_extend
import Mathlib.Data.Rat.BigOperators

public section
open CategoryTheory AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Numerical recursion for homogeneous complex insertions, with the gluing
basis and its left dual extended from rational cohomology. -/
theorem genusZeroTRR_complex
    (Y : SmoothProjectiveComplexVariety)
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)]
    (ν : effectiveNumericalCurveClasses Y.structureMap)
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let HC : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let change := DirectSum.map (rationalToComplexCohomology TY)
    ∀ (a : HC da) (b : HC db) (c : HC dc) (γ : (i : Fin s) → HC (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, HC r := fun i => DirectSum.of HC (d i) (γ i)
      complexDescendantCorrelator Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) ν
            (Fin.cons (DirectSum.of HC da a) (Fin.cons (DirectSum.of HC db b)
              (Fin.cons (DirectSum.of HC dc c) γH))) =
        ∑ dg ∈ Finset.antidiagonal ν,
        ∑ I : Finset (Fin s),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℂ := (-1 : ℂ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            complexDescendantCorrelator Y (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) dg.1
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, HC r)
                (Fin.cons (DirectSum.of HC da a) (fun t => γH (eI t))) (change (T e))) *
            complexDescendantCorrelator Y (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) dg.2
              (Fin.cons (change (Tdual e)) (Fin.cons (DirectSum.of HC db b)
                (Fin.cons (DirectSum.of HC dc c) (fun t => γH (eJ t))))) := by
  classical
  intro TY H N eQ integral HC change a b c γ ι _F _D T Tdual hT hdual γH
  let D := ↥(effectiveNumericalCurveClasses Y.structureMap)
  let W := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Q := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let L := fun (dg : D × D) (I : Finset (Fin s)) =>
    complexDescendantCorrelator Y (I.card + 2)
      (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (p ∘ I.orderEmbOfFin rfl)) 0) dg.1
  let R := fun (dg : D × D) (I : Finset (Fin s)) =>
    complexDescendantCorrelator Y (Iᶜ.card + 3)
      (Fin.cons 0 (Fin.cons l (Fin.cons m (p ∘ Iᶜ.orderEmbOfFin rfl)))) dg.2
  let sign := fun (I : Finset (Fin s)) =>
    (-1 : ℂ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (· < i), d j))
  choose B hB using fun (dg : D × D) (I : Finset (Fin s)) (e : ι) =>
    exists_bulkTRR_split_form I (L dg I) (R dg I) (change (T e)) (change (Tdual e))
  let M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (s + 3) => W) ℂ :=
    ∑ dg ∈ Finset.antidiagonal ν, ∑ I : Finset (Fin s), ∑ e : ι, sign I • B dg I e
  have hm : ∀ (u v w : W) (g : Fin s → W), M (Fin.cons u (Fin.cons v (Fin.cons w g))) =
      ∑ dg ∈ Finset.antidiagonal ν, ∑ I : Finset (Fin s), ∑ e : ι,
        sign I * L dg I (Fin.snoc (α := fun _ => W)
          (Fin.cons u (g ∘ I.orderEmbOfFin rfl)) (change (T e))) *
          R dg I (Fin.cons (change (Tdual e)) (Fin.cons v
            (Fin.cons w (g ∘ Iᶜ.orderEmbOfFin rfl)))) := by
    intro u v w g
    simp only [M, sum_apply, smul_apply, smul_eq_mul, hB, mul_assoc]
  let ds : Fin (s + 3) → ℕ := Fin.cons da (Fin.cons db (Fin.cons dc d))
  let ps : Fin (s + 3) → ℕ := Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))
  have hr : ∀ x : Fin (s + 3) → Q, (∀ i, ∃ z, x i = DirectSum.of H (ds i) z) →
      ((descendantCorrelators Y (s + 3) ps).2 ν x : ℂ) = M (change ∘ x) := by
    intro x hx
    choose z hz using hx
    let u : H da := z 0
    let v : H db := z (Fin.succ 0)
    let w : H dc := z (Fin.succ (Fin.succ 0))
    let g : ∀ i, H (d i) := fun i => z i.succ.succ.succ
    let g' := fun i => DirectSum.of H (d i) (g i)
    have he : x = Fin.cons (DirectSum.of H da u) (Fin.cons (DirectSum.of H db v)
        (Fin.cons (DirectSum.of H dc w) g')) := by
      funext i
      refine Fin.cases (hz 0) (fun j => ?_) i
      refine Fin.cases (hz (Fin.succ 0)) (fun k => ?_) j
      refine Fin.cases (hz (Fin.succ (Fin.succ 0))) (fun r => ?_) k
      simp only [Fin.cons_succ]
      exact hz r.succ.succ.succ
    have hq := genusZeroTRR_numerical Y ν s k l m p da db dc d u v w g T Tdual hT hdual
    dsimp only at hq
    unfold ps
    rw [he, hq, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, hm]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    refine Finset.sum_congr rfl fun dg _ => Finset.sum_congr rfl fun I _ =>
      Finset.sum_congr rfl fun e _ => ?_
    unfold L R sign
    rw [← complexDescendantCorrelator_rational, ← complexDescendantCorrelator_rational,
      Fin.comp_snoc, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons]
    rfl
  refine (complexDescendantCorrelator_eq_of_homogeneous_rational Y _ ps ν ds M hr _ ?_).trans
    (hm _ _ _ _)
  intro i
  refine Fin.cases ⟨a, rfl⟩ (fun j => ?_) i
  refine Fin.cases ⟨b, rfl⟩ (fun k => ?_) j
  refine Fin.cases ⟨c, rfl⟩ (fun r => ?_) k
  simp only [ds, Fin.cons_succ]
  exact ⟨γ r, rfl⟩

end HodgeAtoms

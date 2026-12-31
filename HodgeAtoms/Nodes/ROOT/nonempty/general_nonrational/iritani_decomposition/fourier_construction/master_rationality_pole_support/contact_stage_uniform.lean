module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import Mathlib.Algebra.Ring.Pi

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

theorem ContactStageOperators.commute {n a b : ℕ} {Y B : TopCat.{0}}
    {F : FiniteBorelDescendantStage PUnit.{1} (n + 1) a b Y B}
    {v w} (O : ContactStageOperators F v w) :
    Commute O.divisor.op O.psi ∧ Commute O.divisor.op O.weight.op ∧
      Commute O.psi O.weight.op := by
  let := O.divisor.inv
  let := O.weight.inv
  let := O.inv
  have hp := O.apply
  rw [O.mark] at hp
  have comm (L N : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) L]
      [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) N]
      (f g : Module.End ℚ (DirectSum ℤ (rationalChowGroup (F.M PUnit.unit).X)))
      (hf : ∀ d x, f (DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) d x) =
        DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) (d - 1)
          (firstChernChowOperation (F.M PUnit.unit) (F.hM PUnit.unit) L d x))
      (hg : ∀ d x, g (DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) d x) =
        DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) (d - 1)
          (firstChernChowOperation (F.M PUnit.unit) (F.hM PUnit.unit) N d x)) :
      Commute f g := by
    apply LinearMap.ext
    intro y
    refine directSum_eq_of_lof (f * g) (g * f) (fun d x => ?_) y
    simp only [mul_apply_eq_comp, hf, hg]
    exact congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup (F.M PUnit.unit).X) (d - 1 - 1))
      (firstChernChowOperation_commutativity (F.M PUnit.unit) (F.hM PUnit.unit) L N d x)
  exact ⟨comm O.divisor.line O.cot _ _ O.divisor.apply hp,
    comm O.divisor.line O.weight.line _ _ O.divisor.apply O.weight.apply,
    comm O.cot O.weight.line _ _ hp O.weight.apply⟩

/-- A finite collection of words, each valid over its entire family of stages, has
a common multiple with the same admissibility constraint, even for empty families. -/
theorem contact_stage_word_uniform {ι : Type*} [Fintype ι] (J : ι → Type*)
    (R : ∀ i, J i → Type*) [∀ i j, Ring (R i j)] [∀ i j, Algebra ℚ (R i j)]
    (η ψ χ : ∀ i j, R i j)
    (hc : ∀ i j, Commute (η i j) (ψ i j) ∧ Commute (η i j) (χ i j) ∧
      Commute (ψ i j) (χ i j)) (P : ℕ → Prop)
    (hw : ∀ i, ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ k ∈ K, P k)
        (l e : ℕ) (N : ℕ → ℕ), ∀ j, η i j * χ i j ^ l * ψ i j ^ e *
          ((K.sort (· ≤ ·)).map fun k : ℕ => (η i j + (k : ℚ) • ψ i j) ^ N k).prod = 0) :
    ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ k ∈ K, P k)
        (l e : ℕ) (N : ℕ → ℕ), ∀ i j, η i j * χ i j ^ l * ψ i j ^ e *
          ((K.sort (· ≤ ·)).map fun k : ℕ => (η i j + (k : ℚ) • ψ i j) ^ N k).prod = 0 := by
  classical
  have ev (i : ι) (j : J i) (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ) :
      (η i * χ i ^ l * ψ i ^ e *
        ((K.sort (· ≤ ·)).map fun k : ℕ => (η i + (k : ℚ) • ψ i) ^ N k).prod) j =
      η i j * χ i j ^ l * ψ i j ^ e *
        ((K.sort (· ≤ ·)).map fun k : ℕ => (η i j + (k : ℚ) • ψ i j) ^ N k).prod := by
    have hprod (l : List ℕ) :
        ((l.map fun k : ℕ => (η i + (k : ℚ) • ψ i) ^ N k).prod) j =
        (l.map fun k : ℕ => (η i j + (k : ℚ) • ψ i j) ^ N k).prod := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, Pi.mul_apply, Pi.pow_apply,
          Pi.add_apply, Pi.smul_apply, ih]
    simp only [Pi.mul_apply, Pi.pow_apply, hprod]
  have h := exists_uniform_contact_chern_word_finset Finset.univ (fun i => ∀ j, R i j) η ψ χ
    (fun i _ => funext fun j => (hc i j).1.eq)
    (fun i _ => funext fun j => (hc i j).2.1.eq)
    (fun i _ => funext fun j => (hc i j).2.2.eq) P
  obtain ⟨K, h0, hP, l, e, N, hz⟩ := h (by
    intro i _
    obtain ⟨K, h0, hP, l, e, N, hz⟩ := hw i
    exact ⟨K, h0, hP, l, e, N, funext fun j => (ev i j K l e N).trans (hz j)⟩)
  exact ⟨K, h0, hP, l, e, N, fun i j =>
    (ev i j K l e N).symm.trans (congrFun (hz i (Finset.mem_univ _)) j)⟩

end HodgeAtoms

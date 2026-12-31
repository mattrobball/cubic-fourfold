module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Ring.Int.Parity
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.novikov_word_symm
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.novikov_word_trr
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinaryRulingAtCoefficients_of_words

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The ordinary ruling of the actual potential over its period-topologized
finite-actual-weight Novikov subalgebra (not the energy completion), with the
grading and the dual basis marked by their geometric coefficients. The ruling
includes further admissible coefficient extensions. -/
@[blueprint "ordinary_novikov_potential_formal_ruling"]
theorem ordinaryNovikovPotentialFormalRuling (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (oneIndex : I) (_one : basis oneIndex = 1)
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let R : Type := ↥(novikovRing ℂ Y.over N A hA)
    letI : IsUniformAddGroup R := (novikovRing ℂ Y.over N A hA).toSubring.toAddSubgroup.isUniformAddGroup
    letI : IsTopologicalRing R := (novikovRing ℂ Y.over N A hA).toSubring.instIsTopologicalRing
    let grade := novikov_ring.actualNovikovGrading Y.over N
    let F (m : (ℕ ×ₗ I) →₀ ℕ) : R := ordinaryNovikovDescendantPotential Y N A hA
      (fun j : ℕ ×ₗ I => basis j.2) (fun j => j.1) (fun j => decide (degree j.2 % 2 = 1))
      (fun j r h => by
        obtain ⟨c, hc⟩ := _homogeneous j.2
        have hr : r = degree j.2 := by
          by_contra hne
          apply h
          rw [hc]
          exact DirectSum.of_eq_of_ne _ _ _ hne
        rw [hr]) m
    let pairing (a b : I) : ℂ := ((descendantCorrelators Y 3 (fun _ => 0)).2 0
      ![basis a, basis b, 1] : ℚ)
    ∃ (g : SupercommutativeRing R) (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)),
      (∀ x : R, (grade '' Function.support (fun d => x.val.coeff d)).Finite) ∧
      (∀ (w : ℤ × ZMod 2) (x : R), x ∈ g.grading w ↔
        ∀ d, x.val.coeff d ≠ 0 → (grade d, (0 : ZMod 2)) = w) ∧
      (∀ a b, (∑ c, pairing b c * dual (Pi.single a 1) c) = if b = a then 1 else 0) ∧
      (letI := g
       OrdinaryRulingOnFormalGerm oneIndex degree N dual F) := by
  classical
  intro R grade F pairing
  let _ : IsUniformAddGroup R := (novikovRing ℂ Y.over N A hA).toSubring.toAddSubgroup.isUniformAddGroup
  let _ : IsTopologicalRing R := (novikovRing ℂ Y.over N A hA).toSubring.instIsTopologicalRing
  obtain ⟨g, hfin, hgrade, hopen, hcomp, hscalar, hodd⟩ := FormalRuling.ordinary_admissible Y N A hA
  obtain ⟨D, dual, hD, hcoeff, hinv, hd, hsym⟩ := FormalRuling.ordinary_dual Y N basis degree _homogeneous
  refine ⟨g, dual, hfin, hgrade, hinv, ?_⟩
  let _ : SupercommutativeRing R := g
  let _ : Module ℚ R := Module.compHom R (algebraMap ℚ ℂ)
  obtain ⟨C, hC, hw, heven, hsmall, htail⟩ := FormalRuling.ordinary_words Y N A hA basis degree _homogeneous
  have hu := FormalRuling.novikov_word_unit Y N A hA basis degree C hC _homogeneous oneIndex _one
  have data : FormalRuling.TopologicalWordData oneIndex degree N pairing dual C := by
    refine ⟨?_, hd, hsym, fun w => (hgrade _ _).mpr
      (fun d h => Prod.ext (hw w d h) rfl), hsmall, htail⟩
    refine ⟨FormalRuling.ordinary_unit_degree Y basis degree _homogeneous oneIndex _one,
      fun w => FormalRuling.even_weight_central (A := R)
        ((hgrade _ (C w)).mpr (fun d h => Prod.ext (hw w d h) rfl)),
      fun _ _ _ => Algebra.commutes _ _, fun _ _ _ => Algebra.commutes _ _,
      ?_, ?_, ?_, FormalRuling.novikov_word_symm Y N A hA basis degree _homogeneous C hC,
      ?_, fun w => (hu w).1, fun w => (hu w).2, ?_⟩
    · intro a b h
      have e := hd a b (fun he => h (by rw [he, map_zero]))
      simp only [Nat.odd_iff]
      omega
    · intro i j
      rw [← map_zsmul (algebraMap ℂ R)]
      apply congrArg (algebraMap ℂ R)
      rw [hsym i j, ZMod.val_natCast, ZMod.val_natCast]
      have hp (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hp (degree i) with hi | hi <;> rcases hp (degree j) with hj | hj <;>
        simp [Nat.odd_iff, hi, hj]
    · intro a b
      have e := congrArg (algebraMap ℂ R) (hinv a b)
      rw [map_sum] at e
      simp only [map_mul] at e
      refine e.trans ?_
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab.symm, map_one]
      · rw [if_neg hab, if_neg (Ne.symm hab), map_zero]
    · have eq : FormalRuling.letterDeg degree = fun j => (degree (ofLex j).2 : ℤ) := by
        funext j
        exact FormalRuling.letterDeg_toLex degree (ofLex j).1 (ofLex j).2
      rw [eq]
      exact heven
    · intro m w k a x y
      simp only [hcoeff]
      exact FormalRuling.novikov_word_trr Y N A hA basis degree _homogeneous C hC D hD w k a x y
  have hF : ∀ m, F m = descendantBulkCoefficient
      (fun j : ℕ ×ₗ I => decide (degree (ofLex j).2 % 2 = 1)) m C := by
    intro m
    apply FormalRuling.ordinary_words_bulk Y N A hA basis degree C hC
  rw [ordinaryRulingOnFormalGerm_iff]
  refine ⟨⟨hopen, hcomp, hscalar, hodd⟩, ?_⟩
  intro B rB aB gB uB ugB topB tB hB f hf
  let _ : Module ℚ B := Module.compHom B (algebraMap ℚ ℂ)
  have hbulk : (fun m => f (F m)) = (fun m => descendantBulkCoefficient
      (fun j : ℕ ×ₗ I => decide (degree (ofLex j).2 % 2 = 1)) m (fun w => f (C w))) := by
    funext m
    rw [hF]
    exact descendantBulkCoefficient_map f.toAlgHom.toRingHom.toAddMonoidHom.toRatLinearMap _ m C
  rw [hbulk]
  exact FormalRuling.ordinaryRulingAtCoefficients_of_words (data.map f hf) hB

end HodgeAtoms

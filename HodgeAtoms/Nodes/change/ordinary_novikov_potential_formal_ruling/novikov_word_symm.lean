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

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.absolute_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.curve_comparison.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.absolute
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.tautological
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.word_swap
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import Mathlib.Algebra.Ring.Int.Parity
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter
open scoped Classical

/-- Interchanging two adjacent marked insertions in a signed Novikov descendant word of a homogeneous rational basis multiplies its value by the Koszul sign, including arbitrary cotangent powers. -/
theorem novikov_word_symm
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (b : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (deg : I → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c)
    (C : List (ℕ ×ₗ I) → ↥(novikovRing ℂ Y.over N A hA))
    (hC : ∀ w d, (C w).val.coeff d =
      ((if d = 0 ∧ w.length < 3 then 0 else
        (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
          (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
            (fun i => b (ofLex (w.get i)).2) : ℚ) : ℂ)) :
    ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
    (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
      C (l₁ ++ y :: x :: l₂) := by
  intro l x y r
  apply Subtype.ext
  apply TauCeti.NovikovSeries.ext
  intro d
  let ev : ↥(novikovRing ℂ Y.over N A hA) →+ ℂ :=
    { toFun := fun z => z.val.coeff d
      map_zero' := TauCeti.NovikovSeries.coeff_zero d
      map_add' := fun z w => TauCeti.NovikovSeries.coeff_add z.val w.val d }
  change ev (C (l ++ x :: y :: r)) = ev ((if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) • C (l ++ y :: x :: r))
  refine Eq.trans ?_ (map_zsmul ev (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) (C (l ++ y :: x :: r))).symm
  have evalC (w : List (ℕ ×ₗ I)) : ev (C w) = _ := hC w d
  rw [evalC, evalC]
  have swap := rationalPotentialWord_swap_of_curve_equiv Y d
    (fun j : ℕ ×ₗ I => b (ofLex j).2) (fun j => deg (ofLex j).2) (fun j => (ofLex j).1)
    (fun j => hb (ofLex j).2) (by
      intro n i j _ β
      let τ := Equiv.swap i j
      let p := Stack.chosenStableMapMarkedCotangentPresentation Y n β
        (Stack.stableMapDMRealization_dm Y n β).1
      obtain ⟨ρ, hρ, hπ, hσ⟩ := Stack.exists_relabel_tautologicalCurve Y n β τ
      exact Stack.StableMapMarkedCotangentPresentation.relabel_of_slice Y n β τ p ρ hρ hπ hσ)
    l x y r
  have hdeg (j : ℕ ×ₗ I) : Odd (letterDeg deg j) ↔ deg (ofLex j).2 % 2 = 1 := by
    rw [show letterDeg deg j = (deg (ofLex j).2 : ℤ) from
      letterDeg_toLex deg (ofLex j).1 (ofLex j).2, Int.odd_natCast, Nat.odd_iff]
  dsimp only at swap
  rw [swap]
  by_cases h : deg (ofLex x).2 % 2 = 1 ∧ deg (ofLex y).2 % 2 = 1 <;>
    simp [hdeg, h, smul_eq_mul] <;> split <;> simp

end HodgeAtoms.FormalRuling

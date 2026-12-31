module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.column
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.word_swap
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.bulk_hessian
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.coordinate_shift_flbc
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped Classical in
/-- The marked-curve lift suffices for all primary Hessian columns at every
finite descendant level, including non-admissible bulk exponents. -/
theorem ordinaryPrimaryHessianColumns_of_curve_equiv (Y : SmoothProjectiveComplexVariety)
    (lift : ∀ (n : ℕ) (a b : Fin n), b.val = a.val + 1 →
      ∀ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over),
      let M := (stableMapDMRealization Y n β).X
      let p := chosenStableMapMarkedCotangentPresentation Y n β (stableMapDMRealization_dm Y n β).1
      let r := stableMapRelabelingMorphism Y n β (Equiv.swap a b)
      ∃ φ : StackInGroupoids.Hom p.U p.U, φ.IsFiberwiseEquiv ∧
        Nonempty (Cell(p.U, M; φ.vcomp p.π, p.π.vcomp r.left)) ∧
        ∀ i : Fin n, Nonempty (Cell(M, p.U; (p.σ (Equiv.swap a b i)).vcomp φ,
          Pseudofunctor.StrongTrans.vcomp r.left (p.σ i))))
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing X ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    let change : OrdinaryCohomologyRing X ℚ →+ H :=
      DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    let odd (i : I) := decide (degree i % 2 = 1)
    ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor ∧
      ∀ (d : D) (m : I →₀ ℕ) (a b : I) (k : ℕ),
        let J := Fin (k + 1) ×ₗ I
        let parity (j : J) : ZMod 2 := degree j.2
        let primary (i : I) : J := (0, i)
        let index := Finsupp.mapDomain primary m
        let F (u : {v : J →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
          ordinaryRationalDescendantPotentialCoefficient Y (fun j : J => basis j.2)
            (fun j => j.1.val) (fun j => odd j.2)
            (fun j r h => by
              obtain ⟨c, hc⟩ := _homogeneous j.2
              have hr : r = degree j.2 := by
                by_contra hne
                apply h
                rw [hc]
                exact DirectSum.of_eq_of_ne _ _ _ hne
              rw [hr]) d u.val
        let column := genusZeroFundamentalSolution B (fun i => change (basis i)) odd cor
          (change (basis a)) (odd a) d m (k + 1)
        B column (change (basis b)) = if h : ∀ j, parity j = 1 → index j ≤ 1 then
          (-1 : ℂ) ^ k * (((coordinateShift parity (primary a)
            (coordinateShift parity (Fin.last k, b) F)) ⟨index, h⟩ : ℚ) : ℂ)
          else 0 := by
  classical
  intro X H D change odd
  obtain ⟨B, cor, hIn⟩ := exists_ordinaryFundamentalSolutionInputs Y basis
  refine ⟨B, cor, hIn, ?_⟩
  intro d m a b k J parity primary index F column
  let deg (j : J) := degree j.2
  let power (j : J) := j.1.val
  let ins (j : J) := basis j.2
  let ε (j : J) := odd j.2
  let last : J := (Fin.last k, b)
  let C (w : List J) := if d = 0 ∧ w.length < 3 then (0 : ℚ) else
    (-1 : ℚ) ^ (w.map power).sum *
      (descendantCorrelators Y w.length (fun i => power (w.get i))).2 d
        (fun i => ins (w.get i))
  have hsym := rationalPotentialWord_swap_of_curve_equiv Y d ins deg power
    (fun j => _homogeneous j.2) lift
  have hι : StrictMono primary := by
    intro i j hij
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hij⟩)
  have hmap :
      descendantBulkCoefficient ε index (fun w => C (primary a :: (w ++ [last]))) =
      descendantBulkCoefficient odd m (fun w => C (primary a :: (w.map primary ++ [last]))) :=
    descendantBulkCoefficient_mapDomain_strictMono primary hι ε m _
  have hcnt : index.toMultiset.countP (fun j => ε j = true) = m.toMultiset.toList.countP odd := by
    dsimp only [index]
    rw [← Finsupp.toMultiset_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter]
    conv_lhs => rw [← Multiset.coe_toList m.toMultiset, Multiset.coe_countP]
    apply List.countP_congr
    intro i _
    simp [ε, primary]
  have hc := ordinaryColumn_eq_signed_bulk Y basis odd d m a b k B cor hIn
  change B column (change (basis b)) = (-1 : ℂ) ^ k *
    (((-1 : ℚ) ^ (if odd a then m.toMultiset.toList.countP odd else 0) *
      descendantBulkCoefficient odd m
        (fun w => C (primary a :: (w.map primary ++ [last]))) : ℚ) : ℂ) at hc
  rw [← hmap, ← hcnt] at hc
  refine hc.trans ?_
  by_cases h : ∀ j, parity j = 1 → index j ≤ 1
  ·   rw [dite_eq_left h]
      have he : F = fun v => descendantBulkCoefficient ε v.val C := by
        funext v
        dsimp only [F]
        rw [ordinaryRationalDescendantPotentialCoefficient_eq]
      rw [he]
      have hs := coordinateShift_twice_descendantBulkCoefficient deg C (primary a) last
        ⟨index, h⟩ hsym
      exact congrArg (fun q : ℚ => (-1 : ℂ) ^ k * (q : ℂ)) hs.symm
  ·   rw [dite_eq_right h]
      push Not at h
      obtain ⟨j, hj, hgt⟩ := h
      have hod : ε j = true := by
        exact decide_eq_true (Nat.odd_iff.mp ((zmod2_natCast_eq_one_iff_odd _).mp hj))
      rw [descendantBulkCoefficient_of_repeated ε index _
        ⟨j, Finsupp.mem_support_iff.mpr (by omega), hod, hgt⟩]
      simp

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_induction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

/-- Non-identity coefficients of ordinary fundamental-solution unitarity vanish. -/
@[blueprint "ordinary_fs_unitarity_nonzero"]
theorem ordinaryFSUnitarityNonzero
    (Y : SmoothProjectiveComplexVariety)
    (Ay : InvertibleSheaf Y.scheme) (hAy : IsAmple Y.scheme Ay)
    {I : Type} [Fintype I] [LinearOrder I] [DecidableEq I]
    (basisY : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degreeY : I → ℕ)
    (_homogeneousY : ∀ i, ∃ c, basisY i = DirectSum.of _ (degreeY i) c)
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (_hIn : OrdinaryFundamentalSolutionInputs Y BY corY)
    (a b : I) (d : effectiveNumericalCurveClasses Y.structureMap) (m : I →₀ ℕ)
    (hm : ∀ i, decide (degreeY i % 2 = 1) = true → m i ≤ 1) (N : ℕ)
    (hNonId : ¬(N = 0 ∧ d = 0 ∧ m = 0)) :
    let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let DY := effectiveNumericalCurveClasses Y.structureMap
    let oddY (i : I) := decide (degreeY i % 2 = 1)
    let ωY : AmpleRealDivisorClass Y.scheme :=
      ⟨1, one_pos, fun _ => Ay, fun _ => hAy, fun _ => 1, fun _ => one_pos⟩
    letI : Finset.HasAntidiagonal DY := effectiveCurveAntidiagonal Y.structureMap ωY
    (∑ p ∈ Finset.antidiagonal d,
     ∑ q ∈ Finset.antidiagonal m,
     ∑ j₁ ∈ Finset.range (N + 1),
       let c₁ := genusZeroFundamentalSolution BY (fun i => basisY i) oddY corY
         (basisY a) (oddY a) p.1 q.1 j₁
       let c₂ := genusZeroFundamentalSolution BY (fun i => basisY i) oddY corY
         (basisY b) (oddY b) p.2 q.2 (N - j₁)
       let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
       let mulSign : ℤ := bulkKoszulSign (fun i => if oddY i then 1 else 0) word.get
       let oddCount₂ := q.2.toMultiset.toList.countP oddY
       (-1 : ℂ) ^ j₁ * (mulSign : ℂ) *
         ∑ t : I, (basisY.repr c₁ t) *
           (-1 : ℂ) ^ ((degreeY t % 2) * oddCount₂) *
           BY (basisY t) c₂) = (0 : ℂ) := by
  classical
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap
      ⟨1, one_pos, fun _ => Ay, fun _ => hAy, fun _ => 1, fun _ => one_pos⟩
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  dsimp only
  let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  rw [fsUnit_reindex_orderIso e basisY degreeY BY corY a b d m hm N]
  dsimp only
  have hbasisJ : ∀ j : Fin (Fintype.card I),
      basisY.reindex e.symm.toEquiv j = basisY (e j) := by
    intro j
    simp [Module.Basis.reindex_apply]
  have hb' : ∀ j : Fin (Fintype.card I),
      ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degreeY (e j))),
        basisY.reindex e.symm.toEquiv j = DirectSum.of _ (degreeY (e j)) x := by
    intro j
    obtain ⟨x, hx⟩ := _homogeneousY (e j)
    exact ⟨x, by rw [hbasisJ j]; exact hx⟩
  have hmJ : ∀ j : Fin (Fintype.card I),
      (fun j => decide (degreeY (e j) % 2 = 1)) j = true →
        (m.mapDomain e.symm) j ≤ 1 := by
    intro j hj
    have h2 : m.mapDomain e.symm j = m (e j) := by
      calc m.mapDomain e.symm j
          = m.mapDomain e.symm (e.symm (e j)) := by rw [e.symm_apply_apply]
        _ = m (e j) :=
          Finsupp.mapDomain_apply_of_injective e.symm.injective m (e j)
    rw [h2]
    exact hm (e j) hj
  rw [ordinaryFSUnitarity_fsUnit_eq Y (basisY.reindex e.symm.toEquiv)
    (fun j => degreeY (e j)) (fun j => decide (degreeY (e j) % 2 = 1))
    (fun _ => rfl) hb' BY corY _hIn Ay hAy N (e.symm a) (e.symm b) d
    (m.mapDomain e.symm) hmJ]
  have hmap : ∀ q : I →₀ ℕ, (q.mapDomain e.symm).mapDomain e = q := by
    intro q
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑e ∘ ⇑e.symm) = id := funext (fun i => e.apply_symm_apply i)
    rw [hcomp, Finsupp.mapDomain_id]
  rw [ite_eq_right (fun hcon => hNonId ⟨hcon.1, hcon.2.1, by
    have h2 := hmap m
    rw [hcon.2.2, Finsupp.mapDomain_zero] at h2
    exact h2.symm⟩)]

end HodgeAtoms

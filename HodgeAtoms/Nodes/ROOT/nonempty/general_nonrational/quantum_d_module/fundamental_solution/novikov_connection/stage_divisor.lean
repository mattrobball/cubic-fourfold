module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.Embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import Mathlib.Data.Finset.Lattice.Fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.divisor_stage
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped DirectSum Classical MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

open EquivariantConnection

theorem equivariantNovikovDivisorColumn :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
        [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
        (g : degenerationGeometry X.over I
          ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
            projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
        (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
        (degree : Fin (L + 1) → ℕ),
      let W := masterEquivariantTarget X I
      letI := masterTargetModObj g
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (hunit : φ 0 = 1) (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0),
      let D := ↥(effectiveNumericalCurveClasses W.structureMap)
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
      let Idx := {a : ℕ // 0 < a}
      let bulk := equivariantBulkClass W φ
      let bulkOdd := equivariantBulkOdd degree
      let basisOdd (j : Fin (L + 1)) : Bool := decide (Odd (degree j))
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing correlator →
        ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2),
          let ξH : H :=
            DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
          let char := equivariantDegreeTwoCharacter W ξ
          let prod := fun a => gradedProductCoefficient pairing bulkOdd bulk correlator false ξH (φ a)
          ∀ (a : Fin (L+1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r+1) =
              fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
                (fun e n => (φ.repr (prod a e n)).mapDomain (fun j => (j,0))) d m (-(r : ℤ)) -
              ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r := by
  intro X I hI hsmooth g ω L degree W
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro bW hunit hφ D
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  intro Idx bulk odd basisOdd BW corW hIn ξ ξH char prod o d m j
  let deg := equivariantBulkDegree degree
  let M := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)
  have hb (u : Fin (L+1)) : ∃ x : M (degree u), bW u = DirectSum.of M (degree u) x := by
    refine ⟨bW u (degree u), DFinsupp.ext fun k => ?_⟩
    by_cases hk : k = degree u
    · subst k; rw [DirectSum.of_eq_same]
    exact (hφ u k hk).trans (DirectSum.of_eq_of_ne (β := M) _ _ _ hk).symm
  have hconst (r : ℂ) (x : H) : Polynomial.C r • x = r • x := by
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
      (Polynomial.C r) * x = _
    rw [Polynomial.aeval_C, Algebra.smul_def]
  apply sub_eq_zero.mp
  generalize hx : (_ : H) - (_ : H) = x
  let f := fun u => (bW.repr x u).natDegree
  let s := m.support.sup Subtype.val + Finset.univ.sup f + TopologicalSpace.dim W.scheme + 3
  have hs : m.support.sup Subtype.val + Finset.univ.sup f ≤ s := by dsimp [s]; omega
  have hs' : 2 < s := by dsimp [s]; omega
  obtain ⟨Y,hY,A,hA,B,cor,inclD,res,c,b,hOrd,hinclD,hdown,hsurj,hc,hP,hC,hresC,hnil,hmul,hdiv,hbS⟩ :=
    geometricBorelStage_divisor_models W L bW degree hφ BW corW hIn s hs'.le (by dsimp [s]; omega)
  let ωS : AmpleRealDivisorClass Y.scheme :=
    ⟨1,one_pos,fun _ => A,fun _ => hA,fun _ => 1,fun _ => one_pos⟩
  let := hY
  apply stage_no_kernel BW B res c hP hc bW
  · intro u
    exact le_trans (Finset.le_sup (f := f) (Finset.mem_univ u)) (by omega)
  rw [← hx, map_sub, sub_eq_zero]
  let e : Fin ((s+1)*(L+1)) ↪o Idx := OrderEmbedding.ofStrictMono
    (fun t => ⟨t.val+1, Nat.succ_pos _⟩) (fun _ _ h => Nat.succ_lt_succ h)
  have he (t) : (e t).val = t.val + 1 := rfl
  have hrange (u : Idx) (hu : u.val ≤ s) : u ∈ Set.range e := by
    have hsize : s+1 ≤ (s+1)*(L+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨⟨u.val-1, by omega⟩, Subtype.ext ?_⟩
    rw [he]
    simp only
    omega
  have hm : ↑m.support ⊆ Set.range e := by
    intro u hu
    exact hrange u (le_trans (Finset.le_sup (f := Subtype.val) hu) (by omega))
  let mm := m.comapDomain e (Set.injOn_of_injective e.injective)
  have hmap : mm.mapDomain e = m := Finsupp.mapDomain_comapDomain e e.injective m hm
  have idx (k : Fin (s+1)) (u : Fin (L+1)) :
      equivariantBulkIndex L (e (finProdFinEquiv (k,u))) = (u,k.val) := by
    rw [equivariantBulkIndex_def, he, Nat.add_sub_cancel, finProdFinEquiv_apply_val]
    apply Prod.ext
    · apply Fin.ext
      change (u.val + (L+1) * k.val) % (L+1) = u.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    · change (u.val + (L+1) * k.val) / (L+1) = k.val
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos L), Nat.div_eq_of_lt u.isLt, zero_add]
  have hclass (k : Fin (s+1)) (u : Fin (L+1)) :
      bulk (e (finProdFinEquiv (k,u))) = (Polynomial.X ^ k.val : Polynomial ℂ) • bW u := by
    change equivariantBulkClass W bW _ = Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ) (Polynomial.X ^ k.val) * bW u
    rw [equivariantBulkClass, idx, map_pow, Polynomial.aeval_X]
  have hbase (u) : b u = res (bulk (e u)) := by
    obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective u
    rw [hclass]
    exact (hbS k t).1
  have hhom (u) : ∃ y, b u = DirectSum.of
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg (e u)) y := by
    obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective u
    have hdeg : deg (e (finProdFinEquiv (k,t))) = degree t + 2*k.val := by
      simp [deg, equivariantBulkDegree, idx]
    rw [hdeg]
    exact (hbS k t).2
  have hodd (u) : odd (e u) = decide (deg (e u) % 2 = 1) := by
    simp [odd, deg, equivariantBulkOdd_apply, Nat.odd_iff]
  have hpow (n : ℕ) (hn : n ≤ s) (u : Fin (L+1)) : ∃ t,
      bulk (e t) = (Polynomial.X ^ n : Polynomial ℂ) • bW u ∧
      odd (e t) = decide (Odd (degree u)) := by
    let k : Fin (s+1) := ⟨n, by omega⟩
    refine ⟨finProdFinEquiv (k,u), hclass k u, ?_⟩
    simp [hodd, deg, equivariantBulkDegree, idx, Nat.add_mul_mod_self_left, Nat.odd_iff]
  let t := finProdFinEquiv ((0 : Fin (s+1)),o)
  have hdeg : deg (e t) = degree o := by simp [t, deg, equivariantBulkDegree, idx]
  have ht : b t = res (bW o) := by simpa [t] using (hbS 0 o).1
  have hsmul := (geometricBorelCorrelator_slot_linear W BW corW hIn).2
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  obtain ⟨divS,hdivS,hnum⟩ := hdiv hs' ξ
  rw [← hmap, ← hconst, hresC, map_sub, hmul]
  have hstage := novikovDivisor_stage (M := M) Y b (fun u => deg (e u)) hhom B cor hOrd e odd BW res hsurj
    c s hP bulk hbase corW ωS inclD hinclD hdown hC (fun dd k => hsmul dd k []) hresC hnil
    bW (fun u => decide (Odd (degree u))) hodd hpow ξH divS hdivS t o (by rw [hdeg]; exact hb o)
    ht (by simp [hodd, hdeg, Nat.odd_iff]) d mm j
  rw [hnum] at hstage
  exact hstage

end HodgeAtoms

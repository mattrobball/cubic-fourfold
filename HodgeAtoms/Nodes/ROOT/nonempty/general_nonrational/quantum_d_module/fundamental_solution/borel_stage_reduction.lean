module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import Mathlib.Logic.Equiv.Fin.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_qde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.bulk_class_homogeneous
import HodgeAtoms.Nodes.change.equivariant_product_coefficient.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import Mathlib.Data.Finset.Lattice.Fold

public section
open scoped Classical
open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms
local notation "PosIdx" => {a : ℕ // 0 < a}

theorem bulkQDE_of_borel_stages (W : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over]
    [MulAction ℂˣ (ComplexPoint W.over)] [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap)] :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (L : ℕ) (degree : Fin (L+1) → ℕ) (bW : Module.Basis (Fin (L+1)) (Polynomial ℂ) H)
      (_hb : ∀ o, ∃ x, bW o = DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) (degree o) x)
      (BW : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (corW : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (_models : ∀ bound : ℕ, ∃ s ≥ bound, ∃ (Y : SmoothProjectiveComplexVariety)
        (_hdim : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
        (_ω : AmpleRealDivisorClass Y.scheme)
        (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
          List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses Y.structureMap)
        (res : H →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (c : ℂ)
        (b : Module.Basis (Fin ((s+1)*(L+1))) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        OrdinaryFundamentalSolutionInputs Y B cor ∧ Function.Injective ι ∧
        (∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v) ∧
        Function.Surjective res ∧ c ≠ 0 ∧
        (∀ x y, B (res x) (res y) = c * (BW x y).coeff s) ∧
        (∀ d k xs y, cor (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s) ∧
        (∀ (r : ℂ) x, res (Polynomial.C r • x) = r • res x) ∧
        (∀ x, res ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0) ∧
        ∀ (k : Fin (s+1)) (o : Fin (L+1)),
          b (finProdFinEquiv (k,o)) = res ((Polynomial.X ^ k.val : Polynomial ℂ) • bW o) ∧
          ∃ y, b (finProdFinEquiv (k,o)) = DirectSum.of
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degree o + 2*k.val) y)
      (o : Fin (L+1)) (a : PosIdx) (d : effectiveNumericalCurveClasses W.structureMap)
      (m : PosIdx →₀ ℕ) (j : ℕ),
      let bulk := equivariantBulkClass W ⇑bW
      let deg := equivariantBulkDegree degree
      let odd := equivariantBulkOdd degree
      let p := EquivariantConnection.productCoefficient BW deg (fun t => bulk t (deg t))
        corW (deg a) (bulk a (deg a)) (bW o)
      (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m : ℤ) :
        Polynomial ℂ) • genusZeroFundamentalSolution BW bulk odd corW (bW o)
          (decide (Odd (degree o))) d (m + Finsupp.single a 1) (j+1)) =
      fundamentalSolutionTangentCoefficient BW bulk odd corW bW (fun u => decide (Odd (degree u)))
        (fun dd mm => (bW.repr (p dd mm)).mapDomain (fun u => (u, 0))) d m (-(j : ℤ)) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro L degree bW hb BW corW hIn models o a d m j bulk deg odd p
  let M := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)
  have hφ (u : Fin (L+1)) (k : ℕ) (h : k ≠ degree u) : bW u k = 0 := by
    obtain ⟨x,hx⟩ := hb u
    rw [hx]
    exact DirectSum.of_eq_of_ne _ _ _ h
  have hfull (t : PosIdx) : DirectSum.of M (deg t) (bulk t (deg t)) = bulk t := by
    refine DFinsupp.ext fun k => ?_
    by_cases hk : k = deg t
    · subst k
      exact DirectSum.of_eq_same _ _
    · exact (DirectSum.of_eq_of_ne (β := M) _ _ _ hk).trans
        (equivariantBulkClass_homogeneous W bW degree hφ t k hk).symm
  have hp : p = EquivariantConnection.gradedProductCoefficient BW odd bulk corW
      (odd a) (bulk a) (bW o) := by
    funext dd mm
    dsimp only [p]
    rw [EquivariantConnection.productCoefficient_eq]
    have he : (fun t => DirectSum.of M (deg t) (bulk t (deg t))) = bulk := funext hfull
    rw [he, hfull]
    have hoddEq : (fun t => decide (Odd (deg t))) = odd := by
      funext t
      simp [odd, deg, equivariantBulkOdd_apply]
    rw [hoddEq, show decide (Odd (deg a)) = odd a from congrFun hoddEq a]
  rw [hp]
  apply sub_eq_zero.mp
  generalize hx : (_ : H) - (_ : H) = x
  let f := fun u => (bW.repr x u).natDegree
  obtain ⟨s,hs,Y,hY,ω,B,cor,ι,res,c,b,hOrd,hι,hdown,hsurj,hc,hP,hC,hresC,hnil,hbS⟩ :=
    models (a.val + m.support.sup Subtype.val + Finset.univ.sup f)
  let := hY
  apply stage_no_kernel BW B res c hP hc bW
  · intro u
    exact le_trans (Finset.le_sup (f := f) (Finset.mem_univ u)) (by omega)
  rw [← hx, map_sub, sub_eq_zero]
  let e : Fin ((s+1)*(L+1)) ↪o PosIdx := OrderEmbedding.ofStrictMono
    (fun t => ⟨t.val+1, Nat.succ_pos _⟩) (fun _ _ h => Nat.succ_lt_succ h)
  have he (t) : (e t).val = t.val + 1 := rfl
  have hrange (u : PosIdx) (hu : u.val ≤ s) : u ∈ Set.range e := by
    have hsize : s+1 ≤ (s+1)*(L+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨⟨u.val-1, by omega⟩, Subtype.ext ?_⟩
    rw [he]
    simp only
    omega
  obtain ⟨i, hi⟩ := hrange a (by omega)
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
  rw [← hi, ← hmap]
  exact bulkQDE_stage (M := M) Y b (fun u => deg (e u)) hhom B cor hOrd e odd BW res hsurj
    c s hP bulk hbase corW ω ι hι hdown hC (fun dd k => hsmul dd k []) hresC hnil
    bW (fun u => decide (Odd (degree u))) hodd hpow i t o (by rw [hdeg]; exact hb o)
    ht (by simp [hodd, hdeg, Nat.odd_iff]) d mm j

end HodgeAtoms

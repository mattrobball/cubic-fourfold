module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vertical_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.borel_stage_orientation
import HodgeAtoms.Nodes.def.iritani.borel_algebraic_basis

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary invariants of the finite model in classes of the fibre are, up to one nonzero constant
depending only on the base, the coefficients of the equivariant invariants. -/
@[blueprint "HodgeAtoms.StandardBorelStage.correlator_eq_coeff"]
theorem StandardBorelStage.correlator_eq_coeff {s : ℕ} (hs : 2 ≤ s) (b : StandardBorelBase s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
      (_ : IsRankOneTorusAction W) (V : StandardBorelStage b W)
      (w : ComplexPoint (standardBorelPair s).torsorObject.E)
      [IsClosedImmersion (V.fibre w).left] (n : ℕ)
      (d : effectiveNumericalCurveClasses W.structureMap)
      (x : Fin (n + 1) → BorelCohomologyRing (ComplexPoint W.over) ℂ) (p : Polynomial ℂ),
      IsGeometricBorelDescendantValue W (n + 1) d x (fun _ => 0) p →
      complexDescendantCorrelator V.variety (n + 1) (fun _ => 0)
          (numericalInclusionPushforward (V.fibre w).left (Over.w (V.fibre w)) d)
          (fun i => ordinaryCohomologyPullback ℂ V.points.toContinuousMap
            (borelStageRestriction (ComplexPoint W.over) s (x i))) =
        c * p.coeff s := by
  classical
  obtain ⟨u, hu, hread⟩ := geometricBorel_top_coefficient s
  obtain ⟨hT2, hComp, hChart, o, ho⟩ := exists_borelStageComplexOrientation s
  letI := hT2
  letI := hComp
  letI := hChart
  obtain ⟨tr, htrinj, htr⟩ := borelStage_trace_injective s o
  have he : ∀ (X : TopCat) (v : ℕ) (p : X ⟶ borelApproximation PUnit s) (z : Homology ℂ X v)
      (w : OrdinaryCohomologyRing X ℂ),
      tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 * s)
        (virtualBorelPushforward ℂ (2 * s) v o p z w (2 * s))) =
        (X.singularKronecker ℂ v (w v)).hom z := by
    intro X v p z w
    refine (htr _).trans (Eq.trans ?_ (kronecker_cap_pushforward p v z (w v)))
    refine congrArg (fun a : Homology ℂ (borelApproximation PUnit s) 0 =>
      (borelApproximation PUnit s).singularHomology₀ε (ModuleCat.of ℂ ℂ) a) ?_
    exact (tauCap_capFundamentalClass_modelFun ℂ (2 * s) 0 (Nat.add_zero (2 * s)) o
      (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 * s)
        (virtualBorelPushforward ℂ (2 * s) v o p z w (2 * s)))).symm.trans
      (virtualBorelPushforward_top_cap o p z w)
  refine ⟨tr u, fun h => hu (htrinj (h.trans (map_zero tr).symm)), ?_⟩
  intro W _ _ _ hW V w _ n d x p hp
  letI := V.isIntegral
  letI := V.isProjective
  letI := V.smooth
  let R' : BorelCohomologyRing (ComplexPoint W.over) ℂ →
      OrdinaryCohomologyRing (ComplexPoint V.variety.over) ℂ :=
    fun z => ordinaryCohomologyPullback ℂ V.points.toContinuousMap
      (borelStageRestriction (ComplexPoint W.over) s z)
  obtain ⟨Bs, corS, hS⟩ := ordinaryFSInputsExist V.variety
  obtain ⟨N, bW, _degW, hb1, _hbdeg⟩ := borelHomogeneousBasis_of_algebraic_action W hW
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨j, -⟩ := hb1
    exact Nat.not_lt_zero _ j.isLt
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨-, -, incl, hinj, hj⟩ := associatedBundle_effective_embedding W V.associated V.chart L bW
  obtain ⟨-, hclw, hinclw⟩ := hj w
  have hclass : numericalInclusionPushforward (V.fibre w).left (Over.w (V.fibre w)) d = incl d :=
    DFunLike.congr_fun hinclw d
  obtain ⟨st0, hst0, htop⟩ := hread W (n + 1) d x (fun _ => 0) p hp
  let xs : List (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    List.ofFn (fun i : Fin n => x i.castSucc)
  let y : BorelCohomologyRing (ComplexPoint W.over) ℂ := x (Fin.last n)
  have hlen : (xs ++ [y]).length = n + 1 := by simp [xs]
  have hget : ∀ j : Fin (n + 1),
      (xs ++ [y]).get (Fin.cast hlen.symm j) = x j := by
    intro j
    show ((xs ++ [y])[(Fin.cast hlen.symm j).val]'(Fin.cast hlen.symm j).isLt) = x j
    by_cases hj : j.val < n
    · simp [xs, hj]
    · have hj2 : j.val = n := by have h2 := j.isLt; omega
      simp [xs, y, hj2]
      congr 1
      exact Fin.ext hj2.symm
  have key : ∀ (m : ℕ)
      (st : FiniteBorelDescendantStage (representedStableMapNumericalFiber W d) m s (2 * s)
        (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
      (hst : ∀ c : representedStableMapNumericalFiber W d,
        IsGeometricStableMapBorelStage W m c.val.2 s (st.reindex (fun _ : PUnit.{1} => c)))
      (g : Fin m → OrdinaryCohomologyRing (borelApproximation (ComplexPoint W.over) s) ℂ)
      (powers : Fin m → ℕ)
      (hun : ¬ (d = 0 ∧ m < 3))
      (hm : (xs ++ [y]).length = m)
      (hg : ∀ j : Fin m, g j = borelStageRestriction (ComplexPoint W.over) s
        ((xs ++ [y]).get (Fin.cast hm.symm j)))
      (hpow : ∀ j : Fin m, powers j = if j.val = xs.length then 0 else 0)
      (hcoeff : cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 * s)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber W d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
          (mem_representedStableMapNumericalFiber W d) st g powers) (2 * s)) = p.coeff s • u),
      complexDescendantCorrelator V.variety (n + 1) (fun _ => 0) (incl d)
        (fun i => R' (x i)) = tr u * p.coeff s := by
    intro m st hst g powers hun hm hg hpow hcoeff
    subst hm
    obtain ⟨f, hf, hsum⟩ := geometricBorelStage_verticalCycles W s hs V.bundle b.points V.points
      b.coordinates b.labels V.cover (fun uu j => b.coordinates_val uu j) V.chart V.associated
      incl hinj hj d 0 xs y hun st hst
    have hpow' : powers = (fun i => if i.val = xs.length then 0 else 0) := funext hpow
    have hg' : g = (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j)) :=
      funext hg
    subst hpow'
    subst hg'
    have hLHS : complexDescendantCorrelator V.variety (n + 1) (fun _ => 0) (incl d) (fun i => R' (x i))
        = corS (incl d) 0 (xs.map R') (R' y) := by
      have hpow0 : Fin.snoc (fun _ : Fin n => (0 : ℕ)) 0 = (fun _ : Fin (n + 1) => 0) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      have hins0 : Fin.snoc (fun i : Fin n => R' (x i.castSucc)) (R' (x (Fin.last n)))
          = (fun i => R' (x i)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      have hmap : xs.map R' = List.ofFn (fun i : Fin n => R' (x i.castSucc)) := by
        simp only [xs, List.map_ofFn]
        congr 1
      rw [← hpow0, ← hins0,
        ← ordinaryCorrelator_eq_complexDescendantCorrelator V.variety Bs corS hS (incl d) 0 n
          (fun i : Fin n => R' (x i.castSucc)) (R' (x (Fin.last n))), hmap]
    have hsumfixed := ordinaryCorrelator_eq_sum_fixed V.variety Bs corS hS (incl d) 0 R' xs y
    have hves := verticalEvaluationSum V.variety (incl d) st (fun i => if i.val = xs.length then 0 else 0)
      (TopCat.ofHom V.points.toContinuousMap) f hf hsum
      (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j))
    calc complexDescendantCorrelator V.variety (n + 1) (fun _ => 0) (incl d) (fun i => R' (x i))
        = corS (incl d) 0 (xs.map R') (R' y) := hLHS
      _ = ∑ β ∈ (representedStableMapHomologyClasses_finite V.variety (incl d)).toFinset,
            complexDescendantFixed V.variety (xs ++ [y]).length (fun i => if i.val = xs.length then 0 else 0) β
              (fun i => R' ((xs ++ [y]).get i)) := hsumfixed
      _ = ∑ x' : representedStableMapNumericalFiber W d,
            if h : 0 ≤ (stageCappedCycle st x' (fun i => if i.val = xs.length then 0 else 0)).1 then
              ((TopCat.of (ComplexPoint st.P)).singularKronecker ℂ
                (2 * ((stageCappedCycle st x' (fun i => if i.val = xs.length then 0 else 0)).1).toNat)
                (externalCupProduct ℂ (xs ++ [y]).length st.pr
                  (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j))
                  (2 * ((stageCappedCycle st x' (fun i => if i.val = xs.length then 0 else 0)).1).toNat))).hom
                (qToCHomology _ _ (stageEvaluationCycle st x' (fun i => if i.val = xs.length then 0 else 0) _
                  (Int.toNat_of_nonneg h).symm))
            else 0 := hves
      _ = tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 * s)
            ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber W d) Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
              (mem_representedStableMapNumericalFiber W d) st
              (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j))
              (fun i => if i.val = xs.length then 0 else 0)) (2 * s))) := by
          rw [finiteBorelDescendantCoefficient_eq_sum_cycles d _ _ _ _ st
            (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j))
            (fun i => if i.val = xs.length then 0 else 0) hun _ (fun _ => rfl),
            DirectSum.sum_apply, map_sum, map_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          split
          · rename_i hx
            have ho' := IsGeometricStableMapBorelStage.reindex_orientation (hst x')
            let z := qToCHomology _ _ (stageEvaluationCycle st x' (fun i => if i.val = xs.length then 0 else 0)
              ((stageCappedCycle st x' (fun i => if i.val = xs.length then 0 else 0)).1).toNat
              (Int.toNat_of_nonneg hx).symm)
            let ww := externalCupProduct ℂ (xs ++ [y]).length st.pr
              (fun j => borelStageRestriction (ComplexPoint W.over) s ((xs ++ [y]).get j))
            have heq := virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s _
              st.charts hChart st.orientation o ho' ho st.p z ww
            exact (he _ _ st.p z ww).symm.trans
              (congrArg (fun a => tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 * s)
                (a (2 * s)))) heq.symm)
          · rw [DirectSum.zero_apply, map_zero, map_zero]
      _ = tr (p.coeff s • u) := congrArg tr hcoeff
      _ = tr u * p.coeff s := by rw [map_smul, smul_eq_mul, mul_comm]
  by_cases hun : d = 0 ∧ n + 1 < 3
  · have hcoeff0 : finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber W d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
        (mem_representedStableMapNumericalFiber W d) st0
        (fun j => borelStageRestriction (ComplexPoint W.over) s (x j)) (fun _ => 0) = 0 :=
      finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ st0 _ _ hun
    have hp0 : p.coeff s = 0 := by
      have h0 : p.coeff s • u = 0 := by
        rw [← htop, hcoeff0]
        simp
      exact (smul_eq_zero.mp h0).resolve_right hu
    rw [hp0, mul_zero]
    have hd0 : numericalInclusionPushforward (Z := W) (Y := V.variety) (V.fibre w).left (Over.w (V.fibre w)) d = 0 := by
      rw [hun.1, map_zero]
    rw [hd0, complexDescendantCorrelator_two_unstable V.variety (n + 1) hun.2 (fun _ => 0)]
    simp
  · rw [hclass]
    refine key (n + 1) st0 hst0 (fun j => borelStageRestriction (ComplexPoint W.over) s (x j))
      (fun _ => 0) hun hlen ?hg ?hpow htop
    · intro j
      congr 1
      exact (hget j).symm
    · intro j
      simp

end HodgeAtoms

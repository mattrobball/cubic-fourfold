module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.finite_incidence
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.ordinary_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.insertion_restriction

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A last-mark covector, dualized by the geometric Borel pairing, vanishes on
equivariant maps whose finite stages miss the compact marked supports. -/
theorem geometricBorel_ordered_support
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (d : DW) (k : ℕ) (xs : List HW)
      {U : Type} [TopologicalSpace U] [MulAction ℂˣ U] [ContinuousSMul ℂˣ U]
      (f : C(U, ComplexPoint W.over)) (hf : ∀ (t : ℂˣ) (u : U), f (t • u) = t • f u)
      (_hsupp : ∀ (n : ℕ) (i : Fin n), n = xs.length + 1 → i.val = xs.length →
        ∀ s : ℕ, ∃ K : Set (borelApproximation (ComplexPoint W.over) s), IsCompact K ∧
          (∀ z, borelApproximationMap f hf s z ∉ K) ∧
          ∀ β ∈ representedStableMapHomologyClasses W.over d,
          ∀ stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
            (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit.{1} s),
          IsGeometricStableMapBorelStage W n β s stage →
          ∀ (x : ComplexPoint stage.P)
            (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
            (stage.M PUnit.unit).str m = 𝟙 S →
            (((stage.ev PUnit.unit).left.app ⟨Opposite.op S⟩).toFunctor.obj m).down.as = x.left →
            stage.pr i x ∈ K),
      borelCohomologyRingPullback (R := ℂ) f hf (BW.symm (corW d k xs)) = 0 := by
  intro HW DW bW degreeW homogeneousW BW corW hIn d k xs U _ _ _ f hf hsupp
  let x := BW.symm (corW d k xs)
  have hvan (s : ℕ) (hs : 2 ≤ s) (hl : TopologicalSpace.dim W.scheme ≤ s) :
      borelStageRestriction U s (borelCohomologyRingPullback (R := ℂ) f hf x) = 0 := by
    obtain ⟨V, vd, _, _, B, cor, _, R, c, _, hS, _, _, ⟨e, he⟩, hsur, _, hpair, _⟩ :=
      geometricBorelStage_divisor_models_homeomorph W L bW degreeW homogeneousW BW corW hIn s hs hl
    letI := vd
    let i : Fin (xs.length + 1) := Fin.last xs.length
    obtain ⟨K, hK, hmiss, hmem⟩ := hsupp _ i rfl rfl s
    refine (DFunLike.congr_fun (borelStageRestriction_naturality f hf s) x).trans ?_
    refine ordinaryPairing_restrict_support V (d := TopologicalSpace.dim V.over.left)
      B cor hS (W := borelApproximation (ComplexPoint W.over) s) e K hK
      (borelStageRestriction (ComplexPoint W.over) s x) ?_ (borelApproximationMap f hf s) hmiss
    intro y hy
    obtain ⟨b, rfl⟩ := hsur y
    rw [← he, hpair]
    have hb : BW x b = corW d k xs b := by unfold x; rw [LinearEquiv.apply_symm_apply]
    rw [hb]
    suffices h : (corW d k xs b).coeff s = 0 by rw [h, mul_zero]
    obtain ⟨u, hu, hread⟩ := geometricBorel_top_coefficient s
    let marks := xs ++ [b]
    let j : Fin marks.length := ⟨xs.length, by simp [marks]⟩
    have hj : marks.get j = b := by simp [marks, j, List.getElem_append_right]
    let a (r : Fin marks.length) := if r.val = xs.length then k else 0
    obtain ⟨st, mark, htop⟩ := hread W marks.length d marks.get a (corW d k xs b)
      (hIn.2 d k xs b)
    have hmem' : ∀ β ∈ representedStableMapHomologyClasses W.over d,
        ∀ stage : FiniteBorelDescendantStage PUnit.{1} marks.length s (2*s)
          (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit.{1} s),
        IsGeometricStableMapBorelStage W marks.length β s stage →
        ∀ (z : ComplexPoint stage.P)
          (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
          (stage.M PUnit.unit).str m = 𝟙 S →
          (((stage.ev PUnit.unit).left.app ⟨Opposite.op S⟩).toFunctor.obj m).down.as = z.left →
          stage.pr j z ∈ K := by
      have htrans (n : ℕ) (r : Fin n) (hn : n = xs.length + 1) (hr : r.val = xs.length) :
          ∀ β ∈ representedStableMapHomologyClasses W.over d,
          ∀ stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
            (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit.{1} s),
          IsGeometricStableMapBorelStage W n β s stage →
          ∀ (x : ComplexPoint stage.P)
            (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
            (stage.M PUnit.unit).str m = 𝟙 S →
            (((stage.ev PUnit.unit).left.app ⟨Opposite.op S⟩).toFunctor.obj m).down.as = x.left →
            stage.pr r x ∈ K := by
        subst n
        have heq : r = i := Fin.ext hr
        subst r
        exact hmem
      exact htrans marks.length j (by simp [marks]) rfl
    have hzero := finiteBorelDescendantCoefficient_vanish_on_support W marks.length d s st mark K
      j hmem' (fun r => borelStageRestriction (ComplexPoint W.over) s (marks.get r)) a (by
        intro Z g hg
        rw [hj]
        let g' : Z ⟶ TopCat.of (ComplexPoint V.over) :=
          TopCat.ofHom (e.symm.toContinuousMap.comp g.hom)
        have hh : ∀ z, e (g' z) ∈ K := by
          intro z
          change e (e.symm (g z)) ∈ K
          rw [e.apply_symm_apply]
          exact hg z
        have h := hy Z g' hh
        rw [he, ← ordinaryCohomologyPullback_comp] at h
        have hcomp : e.toContinuousMap.comp g'.hom = g.hom :=
          ContinuousMap.ext (fun z => e.apply_symm_apply (g z))
        rw [hcomp] at h
        exact h)
    rw [hzero, DirectSum.zero_apply, map_zero] at htop
    exact (smul_eq_zero.mp htop.symm).resolve_right hu
  ext q
  let s := q + 2 + TopologicalSpace.dim W.scheme
  have hv := hvan s (by omega) (by omega)
  have hr := borelStageRestriction_compatible U (show q ≤ s by omega)
    (borelCohomologyRingPullback (R := ℂ) f hf x)
  rw [hv, map_zero] at hr
  exact (borelStageRestriction_self_component q _).symm.trans
    (congrArg (fun z => z q) hr.symm)

end HodgeAtoms

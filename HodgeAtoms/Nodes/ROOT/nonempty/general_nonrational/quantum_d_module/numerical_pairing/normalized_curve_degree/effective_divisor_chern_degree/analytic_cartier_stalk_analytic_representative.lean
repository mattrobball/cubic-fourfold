module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Order.Filter.Germ.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_stalk_eval_germ_hom

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- In the library chart at a complex point of a smooth complex curve, the stalk
evaluation ring hom to germs has analytic representatives, and a representative
is nonzero at the centre exactly when the stalk element is a unit. -/
@[blueprint "analytic_cartier_stalk_analytic_representative"]
theorem analyticCartierStalkAnalyticRepresentative
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    (p : ComplexPoint C) :
    ∃ L : C.left.presheaf.stalk p.underlying →+* Filter.Germ
        (nhds (ComplexPoint.localChart C 1 p p 0)) ℂ,
      (∀ (U : C.left.Opens) (hpU : p.underlying ∈ U) (g : Γ(C.left, U)),
        L (C.left.presheaf.germ U p.underlying hpU g) =
          ↑(fun z => Point.evaluate U g
            ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))) ∧
      ∀ t : C.left.presheaf.stalk p.underlying,
        ∃ u : ℂ → ℂ, AnalyticAt ℂ u (ComplexPoint.localChart C 1 p p 0) ∧
          ↑u = L t ∧
          (u (ComplexPoint.localChart C 1 p p 0) ≠ 0 ↔ IsUnit t) := by
  set e := ComplexPoint.localChart C 1 p with he_def
  have hpe : p ∈ e.source := ComplexPoint.mem_localChart_source C 1 p
  have hconst : (fun _ : Fin 1 => e p 0) = e p := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  have hfa : e.symm (fun _ => e p 0) = p := by
    rw [hconst]
    exact e.left_inv hpe
  have hcvec : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    continuousAt_pi.mpr fun _ => continuousAt_id
  have hf : ContinuousAt (fun z : ℂ => e.symm (fun _ => z)) (e p 0) := by
    have hsymm : ContinuousAt (⇑e.symm) (fun _ : Fin 1 => e p 0) := by
      rw [hconst]
      exact e.continuousAt_symm (e.map_source hpe)
    have hcomp := hsymm.comp hcvec
    simpa only [Function.comp_def] using hcomp
  obtain ⟨L, hL⟩ := analyticCartierStalkEvalGermHom C p
    (fun z : ℂ => e.symm (fun _ => z)) hf (by simpa using hfa)
  refine ⟨L, hL, fun t => ?_⟩
  obtain ⟨U, hpU, s, hs⟩ := C.left.presheaf.exists_germ_eq t
  have hV : e.symm (e p) ∈ Point.overOpen U := by
    rw [e.left_inv hpe]
    exact hpU
  have han : AnalyticAt ℂ
      (fun v : Fin 1 → ℂ => Point.evaluate U s (e.symm v)) (e p) :=
    ComplexPoint.analyticAt_localChart_symm_evaluate C 1 p
      (e.map_source hpe) U s hV
  have hcvecA : AnalyticAt ℂ (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    AnalyticAt.pi fun _ => analyticAt_id
  have hau := han.comp_of_eq hcvecA hconst
  have hua : AnalyticAt ℂ
      (fun z : ℂ => Point.evaluate U s (e.symm (fun _ => z))) (e p 0) := by
    simpa only [Function.comp_def] using hau
  refine ⟨fun z => Point.evaluate U s (e.symm (fun _ => z)), hua, ?_, ?_⟩
  · have hformula := hL U hpU s
    rw [hs] at hformula
    exact hformula.symm
  · have hmem : p ∈ Point.overOpen U := hpU
    have hev := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero s p hmem).symm
    have hunit : p.underlying ∈ C.left.basicOpen s ↔
        IsUnit (C.left.presheaf.germ U p.underlying hpU s) :=
      C.left.mem_basicOpen' s ⟨p.underlying, hpU⟩
    have hval : (fun z : ℂ => Point.evaluate U s (e.symm (fun _ => z))) (e p 0) =
        Point.evaluate U s p := by
      simp only [hfa]
    rw [hval, hev]
    show p ∈ Point.overOpen (C.left.basicOpen s) ↔ IsUnit t
    rw [← hs]
    exact hunit

end HodgeAtoms

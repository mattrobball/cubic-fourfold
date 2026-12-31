module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Algebra.Order.Field

public section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace HodgeAtoms

/-- On a smooth complex curve, if regular functions agree up to a unit on an open containing
a complex point, their evaluations in the inverse one-dimensional local chart agree as germs
up to an analytic factor that is nonzero at the chart centre. -/
@[blueprint "curve_inverse_chart_unit_times_germ"]
theorem curveInverseChartUnitTimesGerm
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    (p : ComplexPoint C) (W : C.left.Opens) (hpW : p.underlying ∈ W)
    (a g u : Γ(C.left, W)) (hu : IsUnit u) (heq : a = u * g) :
    let e := ComplexPoint.localChart C 1 p
    let c : ℂ := e p 0
    let fa : ℂ → ℂ := fun z => Point.evaluate W a (e.symm (fun _ : Fin 1 => z))
    let fg : ℂ → ℂ := fun z => Point.evaluate W g (e.symm (fun _ : Fin 1 => z))
    let fu : ℂ → ℂ := fun z => Point.evaluate W u (e.symm (fun _ : Fin 1 => z))
    AnalyticAt ℂ fu c ∧ AnalyticAt ℂ fg c ∧ fu c ≠ 0 ∧ fa =ᶠ[𝓝 c] fu * fg := by
  set e := ComplexPoint.localChart C 1 p with he_def
  set c : ℂ := e p 0 with hc_def
  set fa : ℂ → ℂ := fun z => Point.evaluate W a (e.symm (fun _ : Fin 1 => z))
  set fg : ℂ → ℂ := fun z => Point.evaluate W g (e.symm (fun _ : Fin 1 => z))
  set fu : ℂ → ℂ := fun z => Point.evaluate W u (e.symm (fun _ : Fin 1 => z))
  have hpe : p ∈ e.source := ComplexPoint.mem_localChart_source C 1 p
  have hconst : (fun _ : Fin 1 => e p 0) = e p := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  have hfa : e.symm (fun _ => e p 0) = p := by
    rw [hconst]
    exact e.left_inv hpe
  have hV : e.symm (e p) ∈ Point.overOpen W := by
    rw [e.left_inv hpe]
    exact hpW
  have han_u : AnalyticAt ℂ
      (fun v : Fin 1 → ℂ => Point.evaluate W u (e.symm v)) (e p) :=
    ComplexPoint.analyticAt_localChart_symm_evaluate C 1 p
      (e.map_source hpe) W u hV
  have han_g : AnalyticAt ℂ
      (fun v : Fin 1 → ℂ => Point.evaluate W g (e.symm v)) (e p) :=
    ComplexPoint.analyticAt_localChart_symm_evaluate C 1 p
      (e.map_source hpe) W g hV
  have hcvecA : AnalyticAt ℂ (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    AnalyticAt.pi fun _ => analyticAt_id
  have hfu : AnalyticAt ℂ fu c := by
    have hau := han_u.comp_of_eq hcvecA hconst
    simpa only [fu, c, Function.comp_def, hc_def] using hau
  have hfg : AnalyticAt ℂ fg c := by
    have hag := han_g.comp_of_eq hcvecA hconst
    simpa only [fg, c, Function.comp_def, hc_def] using hag
  have hfu0 : fu c ≠ 0 := by
    have hval : fu c = Point.evaluate W u p := by
      simp only [fu, c, hfa]
    have hev :
        (ConcreteCategory.hom (Point.evaluationHom W ⟨p, hpW⟩)) u =
          Point.evaluate W u p :=
      Point.evaluationHom_apply W ⟨p, hpW⟩ u
    have hunit : IsUnit (Point.evaluate W u p) := by
      rw [← hev]
      exact IsUnit.map (ConcreteCategory.hom (Point.evaluationHom W ⟨p, hpW⟩)) hu
    rw [hval]
    exact IsUnit.ne_zero hunit
  have hevent : fa =ᶠ[𝓝 c] fu * fg := by
    have hcvec : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) c :=
      continuousAt_pi.mpr fun _ => continuousAt_id
    have hsymm : ContinuousAt (⇑e.symm) (fun _ : Fin 1 => c) := by
      change ContinuousAt (⇑e.symm) (fun _ : Fin 1 => e p 0)
      rw [hconst]
      exact e.continuousAt_symm (e.map_source hpe)
    have hcont : ContinuousAt (fun z : ℂ => e.symm (fun _ => z)) c := by
      have hcomp := hsymm.comp hcvec
      simpa only [Function.comp_def, c, hc_def] using hcomp
    have hmem : ∀ᶠ z in 𝓝 c, e.symm (fun _ => z) ∈ Point.overOpen W := by
      have hopen : IsOpen (Point.overOpen W : Set (ComplexPoint C)) :=
        Point.isOpen_overOpen W
      have hp_mem : e.symm (fun _ => c) ∈ Point.overOpen W := by
        simp only [c, hfa]
        exact hpW
      exact hcont.preimage_mem_nhds (hopen.mem_nhds hp_mem)
    filter_upwards [hmem] with z hz
    change fa z = fu z * fg z
    simp only [fa, fu, fg]
    have hmul :
        Point.evaluate W (u * g) (e.symm (fun _ => z)) =
          Point.evaluate W u (e.symm (fun _ => z)) *
            Point.evaluate W g (e.symm (fun _ => z)) := by
      rw [← Point.evaluationHom_apply W ⟨e.symm (fun _ => z), hz⟩,
        ← Point.evaluationHom_apply W ⟨e.symm (fun _ => z), hz⟩,
        ← Point.evaluationHom_apply W ⟨e.symm (fun _ => z), hz⟩]
      exact map_mul (ConcreteCategory.hom (Point.evaluationHom W ⟨e.symm (fun _ => z), hz⟩))
        u g
    rw [heq, hmul]
  exact ⟨hfu, hfg, hfu0, hevent⟩

end HodgeAtoms

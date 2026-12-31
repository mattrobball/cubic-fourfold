module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.Geometry.Manifold.Complex.Chart
public import Mathlib.Analysis.Analytic.Order

public section

open AlgebraicGeometry CategoryTheory IsManifold Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

private theorem transition_analytic
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 1 → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω M]
    (e f : OpenPartialHomeomorph M (Fin 1 → ℂ))
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M)
    (hf : f ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M)
    (p : M) (hpe : p ∈ e.source) (hpf : p ∈ f.source) :
    AnalyticAt ℂ (fun z : ℂ => f (e.symm (fun _ => z)) 0) (e p 0) := by
  have ht := compatible_of_mem_maximalAtlas he hf
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at ht
  have hd : ContDiffOn ℂ ω (e.symm.trans f) (e.symm.trans f).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using ht.1
  have hp : e p ∈ (e.symm.trans f).source := ⟨e.map_source hpe, by
    change e.symm (e p) ∈ f.source
    rwa [e.left_inv hpe]⟩
  have ha := ((hd _ hp).contDiffAt
    ((e.symm.trans f).open_source.mem_nhds hp)).analyticAt
  have hc : AnalyticAt ℂ (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    AnalyticAt.pi fun _ => analyticAt_id
  have ha' := ha.comp_of_eq hc (eq_const_of_subsingleton (e p) 0).symm
  exact (analyticAt_pi_iff.mp ha') 0

/-- Chart independence for `analyticOrderAt`, including its value 0 on a nonanalytic germ. -/
private theorem chart_order_independent
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 1 → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω M]
    (e f : OpenPartialHomeomorph M (Fin 1 → ℂ))
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M)
    (hf : f ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M)
    (p : M) (hpe : p ∈ e.source) (hpf : p ∈ f.source) (s : M → ℂ) :
    analyticOrderAt (fun z : ℂ => s (e.symm (fun _ => z))) (e p 0) =
      analyticOrderAt (fun z : ℂ => s (f.symm (fun _ => z))) (f p 0) := by
  let u : ℂ → ℂ := fun z => f (e.symm (fun _ => z)) 0
  have hp : e p ∈ (e.symm.trans f).source := ⟨e.map_source hpe, by
    change e.symm (e p) ∈ f.source
    rwa [e.left_inv hpe]⟩
  have hconstE : (fun _ : Fin 1 => e p 0) = e p := by
    simpa only [Function.const_def] using (eq_const_of_subsingleton (e p) 0).symm
  have hc : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    continuousAt_pi.mpr fun _ => continuousAt_id
  have hn : ∀ᶠ z in 𝓝 (e p 0), (fun _ : Fin 1 => z) ∈ (e.symm.trans f).source :=
    hc (by simpa only [hconstE] using (e.symm.trans f).open_source.mem_nhds hp)
  have hi : (fun z => s (e.symm (fun _ => z))) =ᶠ[𝓝 (e p 0)]
      (fun z => s (f.symm (fun _ => z))) ∘ u := by
    filter_upwards [hn] with z hz
    dsimp [u, Function.comp_def]
    have hz2 : e.symm (fun _ : Fin 1 => z) ∈ f.source := hz.2
    have hconst : (fun _ : Fin 1 => f (e.symm (fun _ => z)) 0) = f (e.symm (fun _ => z)) := by
      simpa only [Function.const_def] using (eq_const_of_subsingleton (f (e.symm (fun _ => z))) 0).symm
    rw [hconst, f.left_inv hz2]
  have hderiv : deriv u (e p 0) ≠ 0 := by
    let ψ : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
    let ψh : OpenPartialHomeomorph (Fin 1 → ℂ) ℂ := ψ.toHomeomorph.toOpenPartialHomeomorph
    let cM : ChartedSpace ℂ M :=
      { atlas := (fun c : OpenPartialHomeomorph M (Fin 1 → ℂ) => c.trans ψh) '' atlas (Fin 1 → ℂ) M
        chartAt := fun x => (chartAt (Fin 1 → ℂ) x).trans ψh
        mem_chart_source := fun x => ⟨mem_chart_source (Fin 1 → ℂ) x, Set.mem_univ _⟩
        chart_mem_atlas := fun x => ⟨chartAt (Fin 1 → ℂ) x, chart_mem_atlas (Fin 1 → ℂ) x, rfl⟩ }
    have hconj : ∀ g : OpenPartialHomeomorph (Fin 1 → ℂ) (Fin 1 → ℂ),
        g ∈ contDiffGroupoid ω 𝓘(ℂ, Fin 1 → ℂ) →
        ψh.symm.trans (g.trans ψh) ∈ contDiffGroupoid 1 𝓘(ℂ) := by
      intro g hg
      have hg1 : g ∈ contDiffGroupoid 1 𝓘(ℂ, Fin 1 → ℂ) :=
        contDiffGroupoid_le (by simp) hg
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg1 ⊢
      refine ⟨?_, ?_⟩
      · simpa [contDiffPregroupoid, ψh, Function.comp_def] using
          ψ.contDiff.comp_contDiffOn
            (hg1.1.comp ψ.symm.contDiff.contDiffOn (fun y hy => ⟨hy, Set.mem_range_self _⟩))
      · simpa [contDiffPregroupoid, ψh, Function.comp_def] using
          ψ.contDiff.comp_contDiffOn
            (hg1.2.comp ψ.symm.contDiff.contDiffOn (fun y hy => ⟨hy, Set.mem_range_self _⟩))
    have hmem : ∀ g : OpenPartialHomeomorph M (Fin 1 → ℂ),
        g ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M →
        g.trans ψh ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 M _ cM := by
      intro g hg
      rw [IsManifold.mem_maximalAtlas_iff] at hg ⊢
      rintro _ ⟨c, hc, rfl⟩
      have hgc := hg c hc
      have h1 : (g.trans ψh).symm ≫ₕ (c.trans ψh) = ψh.symm.trans ((g.symm ≫ₕ c).trans ψh) := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
          OpenPartialHomeomorph.trans_assoc]
      have h2 : (c.trans ψh).symm ≫ₕ (g.trans ψh) = ψh.symm.trans ((c.symm ≫ₕ g).trans ψh) := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
          OpenPartialHomeomorph.trans_assoc]
      exact ⟨h1 ▸ hconj _ hgc.1, h2 ▸ hconj _ hgc.2⟩
    have h0 := @TauCeti.deriv_symm_trans_ne_zero M _ cM p (e.trans ψh) (f.trans ψh)
      (hmem e he) (hmem f hf) ⟨hpe, Set.mem_univ _⟩ ⟨hpf, Set.mem_univ _⟩
    have hfun : (⇑(f.trans ψh) ∘ ⇑(e.trans ψh).symm) = u := by
      ext z
      rfl
    have hpt : (e.trans ψh) p = e p 0 := rfl
    rwa [hfun, hpt] at h0
  rw [analyticOrderAt_congr hi,
    analyticOrderAt_comp_of_deriv_ne_zero
      (transition_analytic e f he hf p hpe hpf) hderiv]
  simp only [hconstE, e.left_inv hpe]

/-- The chart expression for a regular section is analytic at the chart coordinate of `p`.
It is extended by zero outside the chart target and, within the target, wherever the
inverse-chart point lies over the complement of `U`. -/
private theorem evaluate_analytic
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    (e : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ))
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C))
    (p : ComplexPoint C) (hpe : p ∈ e.source)
    (U : C.left.Opens) (s : Γ(C.left, U)) (hpU : p.underlying ∈ U) :
    AnalyticAt ℂ
      (((fun z : ℂ => fun _ : Fin 1 => z) ⁻¹' e.target).indicator
        (fun z => Point.evaluate U s (e.symm (fun _ => z)))) (e p 0) := by
  let f := ComplexPoint.localChart C 1 p
  have hpf : p ∈ f.source := ComplexPoint.mem_localChart_source C 1 p
  have hf : f ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) :=
    IsManifold.chart_mem_maximalAtlas p
  have hloc := ComplexPoint.analyticAt_localChart_symm_evaluate C 1 p
    (f.map_source hpf) U s (by
      change (f.symm (f p)).underlying ∈ U
      rwa [f.left_inv hpf])
  have hc : AnalyticAt ℂ (fun z : ℂ => fun _ : Fin 1 => z) (f p 0) :=
    AnalyticAt.pi fun _ => analyticAt_id
  have hloc' := hloc.comp_of_eq hc (eq_const_of_subsingleton (f p) 0).symm
  let u : ℂ → ℂ := fun z => f (e.symm (fun _ => z)) 0
  have hconstE : (fun _ : Fin 1 => e p 0) = e p := by
    simpa only [Function.const_def] using (eq_const_of_subsingleton (e p) 0).symm
  have hconstF : (fun _ : Fin 1 => f p 0) = f p := by
    simpa only [Function.const_def] using (eq_const_of_subsingleton (f p) 0).symm
  have hval : u (e p 0) = f p 0 := by
    dsimp [u]
    rw [hconstE, e.left_inv hpe]
  have ha := hloc'.comp_of_eq (transition_analytic e f he hf p hpe hpf) hval
  have hp : e p ∈ (e.symm.trans f).source := ⟨e.map_source hpe, by
    change e.symm (e p) ∈ f.source
    rwa [e.left_inv hpe]⟩
  have hc' : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    continuousAt_pi.mpr fun _ => continuousAt_id
  have hn : ∀ᶠ z in 𝓝 (e p 0), (fun _ : Fin 1 => z) ∈ (e.symm.trans f).source :=
    hc' (by simpa only [hconstE] using (e.symm.trans f).open_source.mem_nhds hp)
  apply ha.congr
  filter_upwards [hn] with z hz
  have htarget : z ∈ (fun z : ℂ => fun _ : Fin 1 => z) ⁻¹' e.target := hz.1
  rw [Set.indicator_of_mem htarget]
  change Point.evaluate U s (f.symm (fun _ => f (e.symm (fun _ => z)) 0)) =
    Point.evaluate U s (e.symm (fun _ => z))
  have hz2 : e.symm (fun _ : Fin 1 => z) ∈ f.source := hz.2
  have hconst : (fun _ : Fin 1 => f (e.symm (fun _ => z)) 0) = f (e.symm (fun _ => z)) := by
    simpa only [Function.const_def] using (eq_const_of_subsingleton (f (e.symm (fun _ => z))) 0).symm
  rw [hconst, f.left_inv hz2]

private theorem exists_evaluate_unit_factor
    (C : Over (Spec ↧ℂ)) (I : C.left.IdealSheafData) (p : ComplexPoint C)
    (U V : C.left.affineOpens) (hpU : p.underlying ∈ U.1) (hpV : p.underlying ∈ V.1)
    (g : Γ(C.left, U)) (h : Γ(C.left, V))
    (hg : g ∈ nonZeroDivisors Γ(C.left, U))
    (hh : h ∈ nonZeroDivisors Γ(C.left, V))
    (hIg : I.ideal U = Ideal.span {g}) (hIh : I.ideal V = Ideal.span {h}) :
    ∃ (W : C.left.affineOpens) (a : Γ(C.left, W)),
      p.underlying ∈ W.1 ∧ Point.evaluate W.1 a p ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, Point.evaluate U.1 g q =
        Point.evaluate W.1 a q * Point.evaluate V.1 h q := by
  obtain ⟨W₀, hW₀, hpW, hWUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show p.underlying ∈ U.1 ⊓ V.1 from ⟨hpU, hpV⟩)
  let W : C.left.affineOpens := ⟨W₀, hW₀⟩
  have hWU : W.1 ≤ U.1 := fun _ hx => (hWUV hx).1
  have hWV : W.1 ≤ V.1 := fun _ hx => (hWUV hx).2
  let rg := C.left.presheaf.map (homOfLE hWU).op
  let rh := C.left.presheaf.map (homOfLE hWV).op
  have hgenG : I.ideal W = Ideal.span {rg g} := by
    rw [← I.map_ideal hWU, hIg, Ideal.map_span, Set.image_singleton]
    rfl
  have hgenH : I.ideal W = Ideal.span {rh h} := by
    rw [← I.map_ideal hWV, hIh, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (show rg g ∈ Ideal.span {rh h} by rw [← hgenH, hgenG]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (show rh h ∈ Ideal.span {rg g} by rw [← hgenG, hgenH]; exact Ideal.mem_span_singleton_self _)
  let φ := C.left.presheaf.germ W.1 p.underlying hpW
  let g₀ := C.left.presheaf.germ U.1 p.underlying hpU g
  let h₀ := C.left.presheaf.germ V.1 p.underlying hpV h
  have hrg : φ (rg g) = g₀ := C.left.presheaf.germ_res_apply (homOfLE hWU) p.underlying hpW g
  have hrh : φ (rh h) = h₀ := C.left.presheaf.germ_res_apply (homOfLE hWV) p.underlying hpW h
  have ha₀ : φ a * h₀ = g₀ := by
    rw [← hrg, ← hrh, ← map_mul]
    exact congrArg φ ha
  have hb₀ : φ b * g₀ = h₀ := by
    rw [← hrg, ← hrh, ← map_mul]
    exact congrArg φ hb
  have hab : φ a * φ b = 1 := by
    apply sub_eq_zero.mp
    apply (mul_right_mem_nonZeroDivisors_eq_zero_iff (Scheme.IdealSheafData.germ_mem_nonZeroDivisors U hpU hg)).mp
    change (φ a * φ b - 1) * g₀ = 0
    rw [sub_mul, one_mul, mul_assoc, hb₀, ha₀, sub_self]
  have hba : φ b * φ a = 1 := by
    apply sub_eq_zero.mp
    apply (mul_right_mem_nonZeroDivisors_eq_zero_iff (Scheme.IdealSheafData.germ_mem_nonZeroDivisors V hpV hh)).mp
    change (φ b * φ a - 1) * h₀ = 0
    rw [sub_mul, one_mul, mul_assoc, ha₀, hb₀, sub_self]
  let u : (C.left.presheaf.stalk p.underlying)ˣ := ⟨φ a, φ b, hab, hba⟩
  have hau : IsUnit (φ a) := ⟨u, rfl⟩
  have hane : Point.evaluate W.1 a p ≠ 0 := by
    rw [Point.evaluate, dite_eq_left (show p.underlying ∈ W.1 from hpW)]
    exact (hau.map p.stalkHom.hom).ne_zero
  refine ⟨W, a, hpW, hane, ?_⟩
  have hn : ∀ᶠ q in 𝓝 p, q ∈ Point.overOpen W.1 :=
    (Point.isOpen_overOpen W.1).mem_nhds hpW
  filter_upwards [hn] with q hq
  rw [Point.evaluate_res hWU g q hq, Point.evaluate_res hWV h q hq]
  have hmap := congrArg (Point.evaluationHom W.1 ⟨q, hq⟩).hom ha
  simp only [← Point.evaluationHom_apply W.1 ⟨q, hq⟩]
  change (Point.evaluationHom W.1 ⟨q, hq⟩).hom (rg g) =
    (Point.evaluationHom W.1 ⟨q, hq⟩).hom a * (Point.evaluationHom W.1 ⟨q, hq⟩).hom (rh h)
  simpa only [map_mul] using hmap.symm

/-- On the actual complex points of a smooth connected projective complex curve,
the analytic order of an evaluated regular Cartier equation is independent of
both its affine neighbourhood/generator and its holomorphic coordinate.
The equations generate the same actual ideal sheaf; compatibility is a conclusion. -/
@[blueprint "change.a2c9f7c8fa8547d013bb953f"]
theorem analyticCartierOrderIndependent
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (p : ComplexPoint C)
    (U V : C.left.affineOpens) (hpU : p.underlying ∈ U.1)
    (hpV : p.underlying ∈ V.1)
    (g : Γ(C.left, U)) (h : Γ(C.left, V))
    (hg : g ∈ nonZeroDivisors Γ(C.left, U))
    (hh : h ∈ nonZeroDivisors Γ(C.left, V))
    (hIg : I.ideal U = Ideal.span {g}) (hIh : I.ideal V = Ideal.span {h})
    (e f : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ))
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C))
    (hf : f ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C))
    (hpe : p ∈ e.source) (hpf : p ∈ f.source) :
    analyticOrderAt (fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) (e p 0) =
      analyticOrderAt (fun z : ℂ => Point.evaluate V.1 h (f.symm (fun _ => z))) (f p 0) := by
  obtain ⟨W, a, hpW, hane, hfactor⟩ :=
    exists_evaluate_unit_factor C I p U V hpU hpV g h hg hh hIg hIh
  have hconstE : (fun _ : Fin 1 => e p 0) = e p := by
    simpa only [Function.const_def] using (eq_const_of_subsingleton (e p) 0).symm
  have hc : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    continuousAt_pi.mpr fun _ => continuousAt_id
  have htarget : ∀ᶠ z in 𝓝 (e p 0),
      z ∈ (fun z : ℂ => fun _ : Fin 1 => z) ⁻¹' e.target :=
    hc (by simpa only [hconstE] using e.open_target.mem_nhds (e.map_source hpe))
  have heval (O : C.left.Opens) (s : Γ(C.left, O)) (hpO : p.underlying ∈ O) :
      AnalyticAt ℂ (fun z : ℂ => Point.evaluate O s (e.symm (fun _ => z))) (e p 0) := by
    apply (evaluate_analytic C e he p hpe O s hpO).congr
    filter_upwards [htarget] with z hz
    exact Set.indicator_of_mem hz _
  have ha := heval W.1 a hpW
  have hhA := heval V.1 h hpV
  have hto : Tendsto (fun z : ℂ => e.symm (fun _ => z)) (𝓝 (e p 0)) (𝓝 p) := by
    have ht := (e.continuousAt_symm (e.map_source hpe)).tendsto.comp
      (by simpa only [hconstE] using hc.tendsto)
    simpa only [Function.comp_def, e.left_inv hpe] using ht
  have hEq : (fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) =ᶠ[𝓝 (e p 0)]
      (fun z : ℂ => Point.evaluate W.1 a (e.symm (fun _ => z))) *
        (fun z : ℂ => Point.evaluate V.1 h (e.symm (fun _ => z))) :=
    hto.eventually hfactor
  have ha0 : analyticOrderAt (fun z : ℂ => Point.evaluate W.1 a (e.symm (fun _ => z)))
      (e p 0) = 0 := by
    apply ha.analyticOrderAt_eq_zero.mpr
    simpa only [hconstE, e.left_inv hpe] using hane
  rw [analyticOrderAt_congr hEq, analyticOrderAt_mul ha hhA, ha0, zero_add]
  exact chart_order_independent e f he hf p hpe hpf (Point.evaluate V.1 h)


end HodgeAtoms

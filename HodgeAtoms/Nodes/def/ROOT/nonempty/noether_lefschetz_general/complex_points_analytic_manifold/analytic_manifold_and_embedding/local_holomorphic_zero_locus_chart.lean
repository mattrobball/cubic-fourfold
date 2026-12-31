module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Open product neighborhoods on which a complex zero locus is a holomorphic graph,
together with its graph homeomorphism. -/
structure HolomorphicZeroLocusChart {d r : ℕ}
    (F : (Fin d → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (a : Fin d → ℂ) (b : Fin r → ℂ) where
  U : Set (Fin d → ℂ)
  V : Set (Fin r → ℂ)
  g : (Fin d → ℂ) → (Fin r → ℂ)
  isOpen_U : IsOpen U
  mem_U : a ∈ U
  isOpen_V : IsOpen V
  mem_V : b ∈ V
  mapsTo : MapsTo g U V
  apply_center : g a = b
  differentiableOn : DifferentiableOn ℂ g U
  zero_iff : ∀ z ∈ U, ∀ w ∈ V, F (z, w) = 0 ↔ w = g z
  graphChart : U ≃ₜ {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0}
  graphChart_apply : ∀ z, (graphChart z : (Fin d → ℂ) × (Fin r → ℂ)) = (z.1, g z.1)
  graphChart_symm_apply : ∀ p, (graphChart.symm p : Fin d → ℂ) = p.1.1

/-- Construct a local graph chart for a polynomial system using the complex implicit function theorem. -/
noncomputable def HolomorphicZeroLocusChart.ofPolynomial
    {d r : ℕ}
    (P : Fin r → MvPolynomial (Fin d ⊕ Fin r) ℂ)
    (F : (Fin d → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (hF : ∀ p, F p = fun i => MvPolynomial.eval (Sum.elim p.1 p.2) (P i))
    (a : Fin d → ℂ) (b : Fin r → ℂ) (hab : F (a, b) = 0)
    (hinv : (fderiv ℂ (fun w => F (a, w)) b).IsInvertible) :
    HolomorphicZeroLocusChart F a b := by
  -- Polynomial functions of the coordinates are complex `C¹`.
  have hpoly : ∀ Q : MvPolynomial (Fin d ⊕ Fin r) ℂ,
      ContDiff ℂ 1 (fun p : (Fin d → ℂ) × (Fin r → ℂ) => MvPolynomial.eval (Sum.elim p.1 p.2) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine hp.mul ?_
      cases i with
      | inl j => exact (contDiff_apply ℂ (fun _ : Fin d => ℂ) j).comp contDiff_fst
      | inr j => exact (contDiff_apply ℂ (fun _ : Fin r => ℂ) j).comp contDiff_snd
  have hFeq : F = fun p i => MvPolynomial.eval (Sum.elim p.1 p.2) (P i) := funext hF
  have hFc : ContDiff ℂ 1 F := by
    rw [hFeq]
    exact contDiff_pi.2 fun i => hpoly (P i)
  have cdf : ContDiffAt ℂ 1 F (a, b) := hFc.contDiffAt
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have if₂ : (fderiv ℂ F (a, b) ∘L .inr ℂ (Fin d → ℂ) (Fin r → ℂ)).IsInvertible := by
    have hd : HasFDerivAt F (fderiv ℂ F (a, b)) (a, b) :=
      (hFc.differentiable one_ne_zero (a, b)).hasFDerivAt
    have := (hd.comp b (hasFDerivAt_prodMk_right a b)).fderiv
    rw [← this]
    exact hinv
  let ψ := cdf.implicitFunction pn if₂
  have hψa : ψ a = b := cdf.implicitFunction_apply_self pn if₂
  have hψcd : ContDiffAt ℂ 1 ψ a := cdf.contDiffAt_implicitFunction pn if₂
  have hkey := cdf.eventually_apply_eq_iff_implicitFunction pn if₂
  rw [hab] at hkey
  choose u hu v hv huv using mem_nhds_prod_iff.1 hkey
  let V := interior v
  have hVo : IsOpen V := isOpen_interior
  have hbV : b ∈ V := mem_interior_iff_mem_nhds.2 hv
  have hVψ : ∀ᶠ z in 𝓝 a, ψ z ∈ V :=
    hψcd.continuousAt.preimage_mem_nhds (hψa ▸ hVo.mem_nhds hbV)
  have hev : ∀ᶠ z in 𝓝 a, ContDiffAt ℂ 1 ψ z := hψcd.eventually (by simp)
  have hS : {z | z ∈ u ∧ ψ z ∈ V ∧ ContDiffAt ℂ 1 ψ z} ∈ 𝓝 a := by
    filter_upwards [hu, hVψ, hev] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  let U := interior {z | z ∈ u ∧ ψ z ∈ V ∧ ContDiffAt ℂ 1 ψ z}
  have hUo : IsOpen U := isOpen_interior
  have haU : a ∈ U := mem_interior_iff_mem_nhds.2 hS
  have hmaps : MapsTo ψ U V := fun z hz => (interior_subset hz).2.1
  have hdiff : DifferentiableOn ℂ ψ U := fun z hz =>
    ((interior_subset hz).2.2.differentiableAt one_ne_zero).differentiableWithinAt
  have hiff : ∀ z ∈ U, ∀ w ∈ V, F (z, w) = 0 ↔ w = ψ z := by
    intro z hz w hw
    have := huv (mk_mem_prod (interior_subset hz).1 (interior_subset hw))
    simp only [mem_ofPred_eq] at this
    rw [this, eq_comm]
  let e : U ≃ₜ {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0} :=
    { toFun := fun z => ⟨(z.1, ψ z.1), ⟨z.2, hmaps z.2⟩, (hiff z.1 z.2 _ (hmaps z.2)).2 rfl⟩
      invFun := fun p => ⟨p.1.1, p.2.1.1⟩
      left_inv := fun z => rfl
      right_inv := fun p => by
        obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, h0⟩ := p
        have hw' : w = ψ z := (hiff z hz w hw).1 h0
        subst hw'
        rfl
      continuous_toFun :=
        (continuous_subtypeVal.prodMk hdiff.continuousOn.domRestrict).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _ }
  exact ⟨U, V, ψ, hUo, haU, hVo, hbV, hmaps, hψa, hdiff, hiff, e,
    fun z => rfl, fun p => rfl⟩

end HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart»
    {d r : ℕ} (_hd : 0 < d) (_hr : 0 < r)
    (P : Fin r → MvPolynomial (Fin d ⊕ Fin r) ℂ)
    (F : (Fin d → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (hF : ∀ p, F p = fun i => MvPolynomial.eval (Sum.elim p.1 p.2) (P i))
    (a : Fin d → ℂ) (b : Fin r → ℂ) (hab : F (a, b) = 0)
    (hinv : (fderiv ℂ (fun w => F (a, w)) b).IsInvertible) :
    ∃ (U : Set (Fin d → ℂ)) (V : Set (Fin r → ℂ)) (g : (Fin d → ℂ) → (Fin r → ℂ)),
      IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧ MapsTo g U V ∧ g a = b ∧
      DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, ∀ w ∈ V, F (z, w) = 0 ↔ w = g z) ∧
      ∃ e : U ≃ₜ {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0},
        (∀ z, (e z : (Fin d → ℂ) × (Fin r → ℂ)) = (z.1, g z.1)) ∧
        (∀ p, (e.symm p : Fin d → ℂ) = p.1.1) ∧
        ∃ _ : ChartedSpace (Fin d → ℂ) {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0},
          IsManifold 𝓘(ℂ, Fin d → ℂ) ω
            {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0} ∧
          ∀ p q : {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ U ×ˢ V ∧ F p = 0},
            chartAt (Fin d → ℂ) p q = q.1.1 := by
  let C := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P F hF a b hab hinv
  have hoe : IsOpenEmbedding
      (fun q : {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ C.U ×ˢ C.V ∧ F p = 0} =>
        q.1.1) := by
    simpa only [Function.comp_def, C.graphChart_symm_apply] using
      C.isOpen_U.isOpenEmbedding_subtypeVal.comp C.graphChart.symm.isOpenEmbedding
  have : Nonempty {p : (Fin d → ℂ) × (Fin r → ℂ) // p ∈ C.U ×ˢ C.V ∧ F p = 0} :=
    ⟨C.graphChart ⟨a, C.mem_U⟩⟩
  refine ⟨C.U, C.V, C.g, C.isOpen_U, C.mem_U, C.isOpen_V, C.mem_V, C.mapsTo,
    C.apply_center, C.differentiableOn, C.zero_iff, C.graphChart, C.graphChart_apply,
    C.graphChart_symm_apply, hoe.singletonChartedSpace, hoe.isManifold_singleton, fun p q => ?_⟩
  exact congrFun (hoe.singletonChartedSpace_chartAt_eq (x := p)) q

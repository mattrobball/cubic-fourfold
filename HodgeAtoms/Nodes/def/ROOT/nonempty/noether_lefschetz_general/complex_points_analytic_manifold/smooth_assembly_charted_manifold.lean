module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart
public import Hironaka.Algebra.Proj.Dehomogenize
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- The supplied pointwise graph charts define a complex analytic manifold structure on the
projective zero locus of a nonzero homogeneous polynomial of any degree in six variables, with
exactly the specified atlas. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_charted_manifold"]
theorem smoothAssembly_chartedManifold
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0) {d : ℕ}
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d)
    [ambient : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ))]
    (A : Fin 6 → OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ))
    (hAtlas : atlas (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) = Set.range A)
    (hA : ∀ j, (A j).source = {q | q.rep j ≠ 0} ∧ (A j).target = Set.univ ∧
      ∀ q ∈ (A j).source, ∀ k, A j q k = projectiveAffineCoords q j (j.succAbove k))
    (hMan : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)))
    (chartOf : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)) →
      OpenPartialHomeomorph
        (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) (Fin 4 → ℂ))
    (hpack : ∀ p : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)),
      ∃ (j : Fin 6) (_hj : p.1.rep j ≠ 0)
        (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
        (s : Fin 4 ⊕ Fin 1 ≃ Fin 5),
        s (Sum.inr 0) = i ∧
        let f : MvPolynomial (Fin 5) ℂ :=
          MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
        MvPolynomial.eval (fun k => projectiveAffineCoords p.1 j (e k).1) (MvPolynomial.pderiv i f) ≠ 0 ∧
        let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
          fun _ => MvPolynomial.rename s.symm f
        let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
          fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
        let a : Fin 4 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1
        let b : Fin 1 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1
        ∃ (hab : G (a, b) = 0)
          (hinv : (fderiv ℂ (fun w => G (a, w)) b).IsInvertible),
          let graph := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P G (fun _ => rfl) a b hab hinv
          let U := graph.U
          let V := graph.V
          let g := graph.g
          let graphChart := graph.graphChart
          p ∈ (chartOf p).source ∧
          (chartOf p).target = U ∧
          (chartOf p).source = {q | q.1.rep j ≠ 0 ∧
            (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U ∧
            (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V} ∧
          ∃ k : (chartOf p).source ≃ₜ
              {q : (Fin 4 → ℂ) × (Fin 1 → ℂ) // q ∈ U ×ˢ V ∧ G q = 0},
            (∀ q, (k q).1 =
              (fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1,
               fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1)) ∧
            (∀ q, chartOf p q.1 = (graphChart.symm (k q)).1) ∧
            ∀ z (_hz : z ∈ U), ∀ t : Fin 5,
              projectiveAffineCoords ((chartOf p).symm z).1 j (e t).1 = Sum.elim z (g z) (s.symm t)) :
    ∃ (charts : ChartedSpace (Fin 4 → ℂ)
        (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)))),
      letI := charts
      atlas (Fin 4 → ℂ) (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) =
        Set.range chartOf ∧
      IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω
        (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) := by
  -- Each chart contains its centre point.
  have hmem : ∀ p : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)),
      p ∈ (chartOf p).source := by
    intro p
    rcases hpack p with ⟨j, hj, e, i, s, hs, hderiv, hab, hinv, hdata⟩
    exact hdata.1
  -- Local package extracted from the graph chart at a point `x`: with an ambient
  -- affine chart `A j` and a reordering `σ`, the ambient coordinates of the point
  -- `x.symm z` are the graph vector `Sum.elim z (g z)` in the `σ` order, and the
  -- chart `chartOf x` reads off the first four of those ambient coordinates.
  have key : ∀ x : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)),
      ∃ (j : Fin 6) (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (σ : Fin 4 ⊕ Fin 1 ≃ Fin 5)
        (g : (Fin 4 → ℂ) → (Fin 1 → ℂ)) (U : Set (Fin 4 → ℂ)),
        (chartOf x).target = U ∧ IsOpen U ∧ DifferentiableOn ℂ g U ∧
        (∀ z ∈ (chartOf x).target, ∀ t : Fin 4 ⊕ Fin 1,
          A j ((chartOf x).symm z).1 (σ t) = Sum.elim z (g z) t) ∧
        (∀ w ∈ (chartOf x).source, ∀ k : Fin 4,
          chartOf x w k = A j w.1 (σ (Sum.inl k))) ∧
        (∀ w ∈ (chartOf x).source, w.1 ∈ (A j).source) := by
    intro x
    rcases hpack x with ⟨j, hj, e, i, s, hs, hderiv, hab, hinv, hdata⟩
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
    let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
      fun _ => MvPolynomial.rename s.symm f
    let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
    let a : Fin 4 → ℂ := fun k => projectiveAffineCoords x.1 j (e (s (Sum.inl k))).1
    let b : Fin 1 → ℂ := fun k => projectiveAffineCoords x.1 j (e (s (Sum.inr k))).1
    let graph := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P G (fun _ => rfl) a b hab hinv
    rcases hdata with ⟨hpoint, htarget, hsource, k, hk, hchart, hcoords⟩
    rcases hA j with ⟨hAjSource, hAjTarget, hAjCoords⟩
    let r : Fin 5 ≃ Fin 5 := (finSuccAboveEquiv j).trans e.symm
    have hL : ∀ z ∈ (chartOf x).target, ∀ t : Fin 4 ⊕ Fin 1,
        A j ((chartOf x).symm z).1 ((s.trans r.symm) t) =
          Sum.elim z (graph.g z) t := by
      intro z hz t
      have hmem' : (chartOf x).symm z ∈ (chartOf x).source :=
        (chartOf x).map_target hz
      rw [htarget] at hz
      rw [hsource] at hmem'
      have hrep : ((chartOf x).symm z).1.rep j ≠ 0 := hmem'.1
      have hAmb : ((chartOf x).symm z).1 ∈ (A j).source := by
        rw [hAjSource]
        exact hrep
      have hindex : j.succAbove ((s.trans r.symm) t) =
          (e (r ((s.trans r.symm) t))).1 := by
        let k := (s.trans r.symm) t
        change j.succAbove k = (e (r k)).1
        calc
          j.succAbove k = (finSuccAboveEquiv j k).1 := by
            rw [finSuccAboveEquiv_apply]
          _ = (e (r k)).1 := by simp [r]
      calc
        A j ((chartOf x).symm z).1 ((s.trans r.symm) t) =
            projectiveAffineCoords ((chartOf x).symm z).1 j
              (j.succAbove ((s.trans r.symm) t)) :=
          hAjCoords ((chartOf x).symm z).1 hAmb ((s.trans r.symm) t)
        _ = projectiveAffineCoords ((chartOf x).symm z).1 j
              (e (r ((s.trans r.symm) t))).1 := by rw [hindex]
        _ = Sum.elim z (graph.g z) (s.symm (r ((s.trans r.symm) t))) :=
          hcoords z hz (r ((s.trans r.symm) t))
        _ = Sum.elim z (graph.g z) t := by simp
    have hfwd : ∀ w ∈ (chartOf x).source, ∀ k : Fin 4,
        chartOf x w k = A j w.1 ((s.trans r.symm) (Sum.inl k)) := by
      intro w hw k
      have hz : chartOf x w ∈ (chartOf x).target := (chartOf x).map_source hw
      have h1 := hL (chartOf x w) hz (Sum.inl k)
      rw [(chartOf x).left_inv hw] at h1
      simpa using h1.symm
    have hsrc : ∀ w ∈ (chartOf x).source, w.1 ∈ (A j).source := by
      intro w hw
      rw [hsource] at hw
      rw [hAjSource]
      exact hw.1
    exact ⟨j, e, s.trans r.symm, graph.g, graph.U, htarget, graph.isOpen_U,
      graph.differentiableOn, hL, hfwd, hsrc⟩
  -- The charted space with atlas the range of `chartOf`.
  let charts : ChartedSpace (Fin 4 → ℂ)
      (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) :=
    { atlas := Set.range chartOf
      chartAt := chartOf
      mem_chart_source := hmem
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  letI := charts
  have hatlas : atlas (Fin 4 → ℂ)
      (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) =
      Set.range chartOf := rfl
  refine ⟨charts, rfl, ?_⟩
  refine isManifold_of_contDiffOn _ _ _ ?_
  intro e₁ e₂ he₁ he₂
  rw [hatlas] at he₁ he₂
  obtain ⟨p, rfl⟩ := he₁
  obtain ⟨q, rfl⟩ := he₂
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  obtain ⟨jp, ep, σp, gp, Up, htargetp, hopenp, hdiffp, hLpform, hfwdp, hsrcp⟩ := key p
  obtain ⟨jq, eq, σq, gq, Uq, htargetq, hopenq, hdiffq, hLqform, hfwdq, hsrcq⟩ := key q
  -- The graph vector `Lp z` in ambient coordinates, in the `σp` order.
  set Lp : (Fin 4 → ℂ) → (Fin 5 → ℂ) :=
    fun z u => Sum.elim z (gp z) (σp.symm u) with hLpDef
  have hgω : ContDiffOn ℂ ω gp Up :=
    hdiffp.contDiffOn_of_finiteDimensional hopenp
  have hLpCont : ContDiffOn ℂ ω Lp (chartOf p).target := by
    rw [htargetp, hLpDef]
    refine contDiffOn_pi' ?_
    intro u
    cases hσ : σp.symm u with
    | inl k =>
        simpa [hσ] using (contDiff_apply ℂ (fun _ : Fin 4 => ℂ) k).contDiffOn
    | inr k =>
        simpa [hσ] using (contDiffOn_pi.mp hgω) k
  haveI : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)) := hMan
  have hBpMax : A jp ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω
      (Projectivization ℂ (Fin 6 → ℂ)) :=
    IsManifold.subset_maximalAtlas (by rw [hAtlas]; exact ⟨jp, rfl⟩)
  have hBqMax : A jq ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω
      (Projectivization ℂ (Fin 6 → ℂ)) :=
    IsManifold.subset_maximalAtlas (by rw [hAtlas]; exact ⟨jq, rfl⟩)
  have hTcont : ContDiffOn ℂ ω ↑((A jp).symm.trans (A jq))
      ((A jp).symm.trans (A jq)).source :=
    TauCeti.contDiffOn_symm_trans_of_mem_maximalAtlas hBpMax hBqMax
  have hDtarget : ∀ z ∈ ((chartOf p).symm.trans (chartOf q)).source,
      z ∈ (chartOf p).target ∧ (chartOf p).symm z ∈ (chartOf q).source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact ⟨by simpa using hz.1, hz.2⟩
  have hLpEq : ∀ z ∈ ((chartOf p).symm.trans (chartOf q)).source,
      Lp z = A jp ((chartOf p).symm z).1 := by
    intro z hz
    obtain ⟨hz1, -⟩ := hDtarget z hz
    rw [hLpDef]
    funext u
    show Sum.elim z (gp z) (σp.symm u) = A jp ((chartOf p).symm z).1 u
    have h1 := hLpform z hz1 (σp.symm u)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hmaps : Set.MapsTo Lp ((chartOf p).symm.trans (chartOf q)).source
      ((A jp).symm.trans (A jq)).source := by
    intro z hz
    obtain ⟨hz1, hxq⟩ := hDtarget z hz
    have hxp : (chartOf p).symm z ∈ (chartOf p).source := (chartOf p).map_target hz1
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · have htgt : (A jp).target = Set.univ := (hA jp).2.1
      show Lp z ∈ (A jp).symm.source
      rw [OpenPartialHomeomorph.symm_source, htgt]
      exact Set.mem_univ _
    · show (A jp).symm (Lp z) ∈ (A jq).source
      rw [hLpEq z hz, (A jp).left_inv (hsrcp _ hxp)]
      exact hsrcq _ hxq
  have hcomp : ContDiffOn ℂ ω (↑((A jp).symm.trans (A jq)) ∘ Lp)
      ((chartOf p).symm.trans (chartOf q)).source :=
    hTcont.comp (hLpCont.mono fun z hz => (hDtarget z hz).1) hmaps
  have hcand : ContDiffOn ℂ ω
      (fun z k => (((A jp).symm.trans (A jq)) (Lp z)) (σq (Sum.inl k)))
      ((chartOf p).symm.trans (chartOf q)).source := by
    refine contDiffOn_pi' ?_
    intro k
    exact (contDiffOn_pi.mp hcomp) (σq (Sum.inl k))
  refine hcand.congr ?_
  intro z hz
  obtain ⟨hz1, hxq⟩ := hDtarget z hz
  have hxp : (chartOf p).symm z ∈ (chartOf p).source := (chartOf p).map_target hz1
  funext k
  show ((chartOf p).symm.trans (chartOf q)) z k =
    (((A jp).symm.trans (A jq)) (Lp z)) (σq (Sum.inl k))
  have e1 : ((chartOf p).symm.trans (chartOf q)) z = chartOf q ((chartOf p).symm z) := rfl
  have e2 : ((A jp).symm.trans (A jq)) (Lp z) = A jq ((A jp).symm (Lp z)) := rfl
  rw [e1, e2, hLpEq z hz, (A jp).left_inv (hsrcp _ hxp)]
  exact hfwdq _ hxq k

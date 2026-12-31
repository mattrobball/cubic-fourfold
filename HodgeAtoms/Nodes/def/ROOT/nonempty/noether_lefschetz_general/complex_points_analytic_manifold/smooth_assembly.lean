module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart
public import Hironaka.Algebra.Proj.Dehomogenize
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_charted_manifold
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_closed_embedding
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_smooth_embedding
import Mathlib.Logic.Equiv.Fin.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords


@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- The smooth structure on the projective zero locus from a family of local analytic
charts: given the ambient complex analytic manifold structure on projective 5-space with
its six affine charts, and a chart of the zero locus at every point with the local
graph-chart package, the zero locus is a complex analytic 4-manifold, closed in projective
5-space, and the inclusion is a smooth embedding. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    [ambient : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ))]
    (A : Fin 6 → OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ))
    (hAtlas : atlas (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) = Set.range A)
    (hA : ∀ j, (A j).source = {q | q.rep j ≠ 0} ∧ (A j).target = Set.univ ∧
      ∀ q ∈ (A j).source, ∀ k, A j q k = projectiveAffineCoords q j (j.succAbove k))
    (hMan : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)))
    (chartOf : cubicFourfoldComplexPoints F hF hhom →
      OpenPartialHomeomorph (cubicFourfoldComplexPoints F hF hhom) (Fin 4 → ℂ))
    (hpack : ∀ p : cubicFourfoldComplexPoints F hF hhom,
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
    ∃ (charts : ChartedSpace (Fin 4 → ℂ) (cubicFourfoldComplexPoints F hF hhom)),
      letI := charts
      atlas (Fin 4 → ℂ) (cubicFourfoldComplexPoints F hF hhom) = Set.range chartOf ∧
      IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (cubicFourfoldComplexPoints F hF hhom) ∧
      Topology.IsClosedEmbedding (fun p : cubicFourfoldComplexPoints F hF hhom => p.1) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
        (fun p : cubicFourfoldComplexPoints F hF hhom => p.1) := by
  obtain ⟨charts, hcharts, hchartsMan⟩ :=
    smoothAssembly_chartedManifold F hF hhom A hAtlas hA hMan chartOf hpack
  letI : ChartedSpace (Fin 4 → ℂ)
    (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) := charts
  exact ⟨charts, hcharts, hchartsMan,
    smoothAssembly_closedEmbedding (fun _ : Fin 1 => F) (fun _ => 3) (fun _ => hhom),
    (by
      have hGraph : ∀ p : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)),
          ∃ (cX : OpenPartialHomeomorph
            (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) (Fin 4 → ℂ))
            (cY : OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ))
            (s : (Fin 4 ⊕ Fin 1) ≃ Fin 5)
            (g : (Fin 4 → ℂ) → (Fin 1 → ℂ)),
            cX ∈ atlas (Fin 4 → ℂ)
              (↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))) ∧
            cY ∈ atlas (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) ∧
            p ∈ cX.source ∧ p.1 ∈ cY.source ∧
            DifferentiableOn ℂ g cX.target ∧
            ∀ z ∈ cX.target, ∀ t : Fin 4 ⊕ Fin 1,
              cY (cX.symm z).1 (s t) = Sum.elim z (g z) t := by
        intro p
        rcases hpack p with ⟨j, hj, e, i, s, hs, hderiv, hab, hinv, hdata⟩
        let f : MvPolynomial (Fin 5) ℂ :=
          MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
        let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
          fun _ => MvPolynomial.rename s.symm f
        let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
          fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
        let a : Fin 4 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1
        let b : Fin 1 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1
        let graph := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P G (fun _ => rfl) a b hab hinv
        let g := graph.g
        rcases hdata with ⟨hpoint, htarget, hsource, k, hk, hchart, hcoords⟩
        rcases hA j with ⟨hAjSource, hAjTarget, hAjCoords⟩
        let r : Fin 5 ≃ Fin 5 := (finSuccAboveEquiv j).trans e.symm
        refine ⟨chartOf p, A j, s.trans r.symm, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcharts]
          exact ⟨p, rfl⟩
        · rw [hAtlas]
          exact ⟨j, rfl⟩
        · exact hpoint
        · rw [hAjSource]
          exact hj
        · rw [htarget]
          exact graph.differentiableOn
        · intro z hz t
          have hmem : (chartOf p).symm z ∈ (chartOf p).source :=
            (chartOf p).map_target hz
          rw [htarget] at hz
          rw [hsource] at hmem
          have hrep : ((chartOf p).symm z).1.rep j ≠ 0 := hmem.1
          have hAmb : ((chartOf p).symm z).1 ∈ (A j).source := by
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
            A j ((chartOf p).symm z).1 ((s.trans r.symm) t) =
                projectiveAffineCoords ((chartOf p).symm z).1 j
                  (j.succAbove ((s.trans r.symm) t)) :=
              hAjCoords ((chartOf p).symm z).1 hAmb ((s.trans r.symm) t)
            _ = projectiveAffineCoords ((chartOf p).symm z).1 j
                  (e (r ((s.trans r.symm) t))).1 := by rw [hindex]
            _ = Sum.elim z (g z) (s.symm (r ((s.trans r.symm) t))) :=
              hcoords z hz (r ((s.trans r.symm) t))
            _ = Sum.elim z (g z) t := by simp
      have hEmbed : Topology.IsEmbedding
          (fun p : cubicFourfoldComplexPoints F hF hhom => p.1) := by
        exact Topology.IsEmbedding.subtypeVal
      exact smoothAssembly_smoothEmbedding
        (X := ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)))
        (f := fun p : ↥(TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)) => p.1)
        hchartsMan hMan hEmbed hGraph)⟩

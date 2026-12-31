module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.ambient_manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.local_data_at_point
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.invertible_derivative
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.induced_chart
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.Dehomogenize
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface

public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- The projective zero locus of a smooth cubic in `P⁵(ℂ)`, with its subspace topology,
admits the ambient and induced complex analytic manifold structures described below. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let X := cubicFourfoldComplexPoints F hF hhom
    ∃ (ambient : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ))),
      letI := ambient
      ∃ (A : Fin 6 → OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ)),
        atlas (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) = Set.range A ∧
        (∀ j, (A j).source = {q | q.rep j ≠ 0} ∧ (A j).target = Set.univ ∧
          ∀ q ∈ (A j).source, ∀ k, A j q k = projectiveAffineCoords q j (j.succAbove k)) ∧
        IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)) ∧
        ∃ (charts : ChartedSpace (Fin 4 → ℂ) X),
          letI := charts
          IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω X ∧
          Topology.IsClosedEmbedding (fun p : X => p.1) ∧
          Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
            (fun p : X => p.1) ∧
          ∀ c ∈ atlas (Fin 4 → ℂ) X,
            ∃ (p : X) (_hp : p ∈ c.source) (j : Fin 6) (_hj : p.1.rep j ≠ 0)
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
                c.target = U ∧
                c.source = {q | q.1.rep j ≠ 0 ∧
                  (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U ∧
                  (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V} ∧
                ∃ k : c.source ≃ₜ
                    {q : (Fin 4 → ℂ) × (Fin 1 → ℂ) // q ∈ U ×ˢ V ∧ G q = 0},
                  (∀ q, (k q).1 =
                    (fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1,
                     fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1)) ∧
                  (∀ q, c q.1 = (graphChart.symm (k q)).1) ∧
                  ∀ z (_hz : z ∈ U), ∀ t : Fin 5,
                    projectiveAffineCoords (c.symm z).1 j (e t).1 = Sum.elim z (g z) (s.symm t) := by
  classical
  obtain ⟨ambient, A, hAtlas, hA, hMan⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.ambient_manifold»
  have key : ∀ p : cubicFourfoldComplexPoints F hF hhom,
      ∃ (c : OpenPartialHomeomorph (cubicFourfoldComplexPoints F hF hhom) (Fin 4 → ℂ))
        (j : Fin 6) (_hj : p.1.rep j ≠ 0) (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
        (s : Fin 4 ⊕ Fin 1 ≃ Fin 5),
        p ∈ c.source ∧ s (Sum.inr 0) = i ∧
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
          c.target = U ∧
          c.source = {q | q.1.rep j ≠ 0 ∧
            (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U ∧
            (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V} ∧
          ∃ k : c.source ≃ₜ
              {q : (Fin 4 → ℂ) × (Fin 1 → ℂ) // q ∈ U ×ˢ V ∧ G q = 0},
            (∀ q, (k q).1 =
              (fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1,
               fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1)) ∧
            (∀ q, c q.1 = (graphChart.symm (k q)).1) ∧
            ∀ z (_hz : z ∈ U), ∀ t : Fin 5,
              projectiveAffineCoords (c.symm z).1 j (e t).1 = Sum.elim z (g z) (s.symm t) := by
    intro p
    obtain ⟨j, hj, e, i, s, hsi, hderiv, hab⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.local_data_at_point»
        F hF hhom hsmooth p
    have hinv :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.invertible_derivative»
        F hF hhom p j hj e i s hsi hderiv hab
    dsimp only at hderiv hab hinv
    obtain ⟨c, hpp, htarget, hsource, k, hk1, _, hk2, hk3⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.induced_chart»
        F hF hhom p j hj e i s hsi hab hinv
    exact ⟨c, j, hj, e, i, s, hpp, hsi, hderiv, hab, hinv, htarget, hsource, k, hk1, hk2, hk3⟩
  choose chartOf jOf hjOf eOf iOf sOf hrest using key
  have hpack : ∀ p : cubicFourfoldComplexPoints F hF hhom,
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
              projectiveAffineCoords ((chartOf p).symm z).1 j (e t).1 = Sum.elim z (g z) (s.symm t) := by
    intro p
    obtain ⟨hp, hsi, hderiv, hab, hinv, htarget, hsource, k, hk1, hk2, hk3⟩ := hrest p
    exact ⟨jOf p, hjOf p, eOf p, iOf p, sOf p, hsi, hderiv, hab, hinv, hp, htarget, hsource, k,
      hk1, hk2, hk3⟩
  obtain ⟨charts, hatlasX, hManX, hClosed, hSmooth⟩ :=
    @«def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly»
      F hF hhom ambient A hAtlas hA hMan chartOf (by
        intro p
        obtain ⟨j, hj, e, i, s, hsi, hlocal⟩ := hpack p
        exact ⟨j, hj, e, i, s, hsi, hlocal⟩)
  refine ⟨ambient, A, hAtlas, hA, hMan, charts, hManX, hClosed, hSmooth, ?_⟩
  intro c hc
  rw [hatlasX] at hc
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨j, hj, e, i, s, hsi, hderiv, hab, hinv, hp, htarget, hsource, k, hk1, hk2, hk3⟩ := hpack p
  exact ⟨p, hp, j, hj, e, i, s, hsi, hderiv, hab, hinv, htarget, hsource, k, hk1, hk2, hk3⟩

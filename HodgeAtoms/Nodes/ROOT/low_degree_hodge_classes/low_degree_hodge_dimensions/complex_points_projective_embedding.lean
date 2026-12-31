module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import Oka.Polynomial
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Subobject.MonoOver
public import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Geometry.Manifold.Immersion
import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Real
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complex points of a smooth projective scheme over `ℂ` of relative dimension `d` admit a
holomorphic immersion into a complex projective space that is a closed topological embedding. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding"]
theorem complexPoint_projective_embedding
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ n : ℕ, ∃ f : ComplexPoint X → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f ∧
        Topology.IsClosedEmbedding f := by
  obtain ⟨P⟩ := ‹IsProjective X.hom›.nonempty_presentation
  let n : ℕ := P.ambientDimension
  let Pn : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
  let i : X ⟶ Pn := Over.homMk P.immersion P.immersion_toBase
  have : IsClosedImmersion i.left := P.isClosedImmersion
  have : SmoothOfRelativeDimension n Pn.hom := projective_space_smooth_relative_dimension n
  have hEmb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map i : ComplexPoint X → ComplexPoint Pn) :=
    closedImmersion_complexPoint_isSmoothEmbedding i n d
  have hClosed : Topology.IsClosedEmbedding
      (Point.map i : ComplexPoint X → ComplexPoint Pn) :=
    ComplexPoint.isClosedEmbedding_map_of_closedImmersion i
  -- Step 1: Homeomorphism `φ : TauCeti.ComplexProjectiveSpace n ≃ₜ ComplexPoint Pn`.
  let hProj := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
  let ψ : TauCeti.ComplexProjectiveSpace n → ComplexPoint Pn :=
    ComplexProjectiveSpace.projectivizationToComplexPoint ∘ hProj
  have hψ_cont : Continuous ψ := by
    have hc : @Continuous (Projectivization ℂ (Fin (n + 1) → ℂ)) (ComplexPoint Pn)
        Projectivization.instTopologicalSpace Point.analyticTopology
        ComplexProjectiveSpace.projectivizationToComplexPoint :=
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
    exact hc.comp hProj.continuous
  have hψ_bij : Function.Bijective ψ :=
    ⟨(projectivization_injective n).comp hProj.injective,
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint.comp hProj.surjective⟩
  let φ : TauCeti.ComplexProjectiveSpace n ≃ₜ ComplexPoint Pn :=
    hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ_bij)
  -- Helper identity: on the `k`-th affine parametrization, `φ` factors through `chartAffineComplexPointMap k`.
  have hφ_affineParam : ∀ (k : Fin (n + 1)) (z : Fin n → ℂ),
      φ (TauCeti.ComplexProjectiveSpace.affineParam k z) =
        ComplexProjectiveSpace.chartAffineComplexPointMap k
          ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm
            (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)) := by
    intro k z
    have hv_ne : (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) ≠ 0 := by
      intro h
      have h1 : Fin.insertNth (α := fun _ ↦ ℂ) k 1 z k = 0 := congrFun h k
      simp at h1
    have hvk : (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) k ≠ 0 := by simp
    have hline : hProj (TauCeti.ComplexProjectiveSpace.affineParam k z) =
        Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) hv_ne := by
      dsimp only [hProj]
      rw [TauCeti.ComplexProjectiveSpace.affineParam_def,
        TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(‖TauCeti.ComplexProjectiveSpace.affineVector k z‖⁻¹ : ℝ), ?_⟩
      ext j
      change (‖TauCeti.ComplexProjectiveSpace.affineVector k z‖⁻¹ : ℝ) *
          Fin.insertNth (α := fun _ ↦ ℂ) k 1 z j =
        (TauCeti.ComplexProjectiveSpace.affineUnitVector k z :
          EuclideanSpace ℂ (Fin (n + 1))) j
      rw [TauCeti.ComplexProjectiveSpace.affineUnitVector_apply]
      congr 1
      induction j using k.succAboveCases with
      | x => simp
      | p j => simp
    change ComplexProjectiveSpace.projectivizationToComplexPoint
      (hProj (TauCeti.ComplexProjectiveSpace.affineParam k z)) = _
    rw [hline, ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    have hrat : ComplexProjectiveSpace.vectorChartRatios k
        ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 z, hvk⟩ =
        Fin.insertNth (α := fun _ ↦ ℂ) k 1 z := by
      simp [ComplexProjectiveSpace.vectorChartRatios]
    have hchart := ComplexProjectiveSpace.chartVectorToComplexPoint_eq k
      ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 z, hvk⟩
    simpa [ComplexProjectiveSpace.vectorChartToAffinePoint, hrat] using hchart.symm
  -- Step 2: `φ` is `C^ω` (holomorphic).
  have hφ_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω φ := by
    intro p
    obtain ⟨k, hpk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
    let z₀ : Fin n → ℂ := TauCeti.ComplexProjectiveSpace.affineChart k p
    have hchart_at : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart k) p :=
      (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ω).contMDiffAt
        ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hpk)
    have hφ_z0 : φ (TauCeti.ComplexProjectiveSpace.affineParam k z₀) = φ p := by
      rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply,
        (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hpk)]
    have hcomp_at : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (fun z : Fin n → ℂ ↦ φ (TauCeti.ComplexProjectiveSpace.affineParam k z)) z₀ := by
      rw [contMDiffAt_iff]
      refine ⟨(φ.continuous.comp (TauCeti.ComplexProjectiveSpace.continuous_affineParam k)).continuousAt, ?_⟩
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        modelWithCornersSelf_coe, Set.range_id, Function.comp_id, id_eq]
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
      change ContDiffWithinAt ℂ ω
        (fun z : Fin n → ℂ ↦ ComplexPoint.localChart Pn n
          (φ (TauCeti.ComplexProjectiveSpace.affineParam k z₀))
          (φ (TauCeti.ComplexProjectiveSpace.affineParam k z))) Set.univ z₀
      rw [hφ_z0]
      suffices hAnal : AnalyticAt ℂ
          (fun z : Fin n → ℂ ↦
            ComplexPoint.localChart Pn n (φ p)
              (φ (TauCeti.ComplexProjectiveSpace.affineParam k z))) z₀ by
        exact hAnal.contDiffAt.contDiffWithinAt
      refine AnalyticAt.pi fun j ↦ ?_
      let ins : (Fin n → ℂ) → (Fin (n + 1) → ℂ) :=
        fun z ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z
      let D := ComplexPoint.localEtaleCoordinates Pn n (φ p)
      let V : Pn.left.Opens := D.ambientCoordinateOpen
      let s : Γ(Pn.left, V) := D.ambientCoordinateSection j
      let fk : Over.mk (ComplexPoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ) ⟶ Pn :=
        Over.homMk (ComplexProjectiveSpace.chartAffineToProjectiveSpace k)
          (ComplexProjectiveSpace.chartAffineToProjectiveSpace_over k)
      let W : (ComplexPoint.complexAffineSpace (Fin (n + 1))).Opens := fk.left ⁻¹ᵁ V
      let t : Γ(ComplexPoint.complexAffineSpace (Fin (n + 1)), W) := fk.left.app V s
      have hφp_src : φ p ∈ (ComplexPoint.localChart Pn n (φ p)).source :=
        ComplexPoint.mem_localChart_source Pn n (φ p)
      have hφp_V : φ p ∈ Point.overOpen V := by
        have hmem := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
          Pn n (φ p) (φ p) hφp_src
        simpa only [V, D, LocalEtaleCoordinates.ambientCoordinateOpen,
          Scheme.Opens.ι_image_top] using hmem
      have hz0_W : (ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z₀) ∈ Point.overOpen W := by
        rw [← Point.mem_overOpen_map_iff fk]
        change ComplexProjectiveSpace.chartAffineComplexPointMap k
          ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z₀)) ∈ Point.overOpen V
        rw [← hφ_affineParam k z₀, hφ_z0]
        exact hφp_V
      have hz0_W' : ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z₀)).underlying ∈
          (W : Set (ComplexPoint.complexAffineSpace (Fin (n + 1)))) := hz0_W
      obtain ⟨g, hgW, hz0_g⟩ :=
        (isAffineOpen_top (ComplexPoint.complexAffineSpace (Fin (n + 1)))).exists_basicOpen_le
          ⟨((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z₀)).underlying, hz0_W'⟩ trivial
      let t' : Γ(ComplexPoint.complexAffineSpace (Fin (n + 1)),
          (ComplexPoint.complexAffineSpace (Fin (n + 1))).basicOpen g) :=
        (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map (homOfLE hgW).op t
      obtain ⟨m, a, hdiv⟩ := Point.exists_evaluate_basicOpen_eq_div
        (X := Over.mk (ComplexPoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ))
        (isAffineOpen_top (ComplexPoint.complexAffineSpace (Fin (n + 1)))) g t'
      have hins_an : AnalyticAt ℂ ins z₀ := by
        refine AnalyticAt.pi fun l ↦ ?_
        induction l using k.succAboveCases with
        | x =>
          simp only [Fin.insertNth_apply_same]
          exact analyticAt_const
        | p l =>
          simp only [Fin.insertNth_apply_succAbove]
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).analyticAt z₀
      have ha_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a)) z₀ :=
        (MvPolynomial.analyticAt_eval (ComplexPoint.affineGlobalPolynomial a) (ins z₀)).comp hins_an
      have hg_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g)) z₀ :=
        (MvPolynomial.analyticAt_eval (ComplexPoint.affineGlobalPolynomial g) (ins z₀)).comp hins_an
      have hg_ne : MvPolynomial.eval (ins z₀) (ComplexPoint.affineGlobalPolynomial g) ≠ 0 := by
        rw [← ComplexPoint.evaluate_affineSpaceEquiv_symm_top g (ins z₀)]
        exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
          (X := Over.mk (ComplexPoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ))
          (U := ⊤) g _ trivial).mp hz0_g
      have hrat_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a) /
            MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g) ^ m) z₀ :=
        ha_an.div (hg_an.pow m) (pow_ne_zero m hg_ne)
      apply hrat_an.congr
      have hcont1 : ContinuousAt (fun z ↦ φ (TauCeti.ComplexProjectiveSpace.affineParam k z)) z₀ :=
        (φ.continuous.comp (TauCeti.ComplexProjectiveSpace.continuous_affineParam k)).continuousAt
      have hnbd1 : (fun z ↦ φ (TauCeti.ComplexProjectiveSpace.affineParam k z)) ⁻¹'
          (ComplexPoint.localChart Pn n (φ p)).source ∈ nhds z₀ :=
        hcont1 ((ComplexPoint.localChart Pn n (φ p)).open_source.mem_nhds (by simpa [hφ_z0] using hφp_src))
      have hcont2 : ContinuousAt
          (fun z ↦ (ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z)) z₀ :=
        ((ComplexPoint.affineSpaceHomeomorph (Fin (n + 1))).symm.continuous.comp
          (continuous_const.finInsertNth k continuous_id)).continuousAt
      have hnbd2 : (fun z ↦ (ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z)) ⁻¹'
          Point.overOpen ((ComplexPoint.complexAffineSpace (Fin (n + 1))).basicOpen g) ∈ nhds z₀ :=
        hcont2 ((Point.isOpen_overOpen _).mem_nhds hz0_g)
      filter_upwards [hnbd1, hnbd2] with z hz1 hz2
      rw [ComplexPoint.localChart_apply_component_eq_evaluate Pn n (φ p) _ hz1 j]
      dsimp only
      rw [hφ_affineParam k z]
      change MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a) /
        MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g) ^ m =
        Point.evaluate V s (Point.map fk ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z)))
      have hz2' : (ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z) ∈
          Point.overOpen ((ComplexPoint.complexAffineSpace (Fin (n + 1))).basicOpen g) := hz2
      have hdiv_z := hdiv ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm (ins z)) hz2'
      dsimp only [t', Over.mk_left] at hdiv_z
      rw [Point.evaluate_map fk V s, Point.evaluate_res hgW t _ hz2']
      dsimp only [Over.mk_left]
      rw [hdiv_z, ComplexPoint.evaluate_affineSpaceEquiv_symm_top,
        ComplexPoint.evaluate_affineSpaceEquiv_symm_top]
    have hcomp := hcomp_at.comp p hchart_at
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hpk] with x hx
    change φ x = φ (TauCeti.ComplexProjectiveSpace.affineParam k
      (TauCeti.ComplexProjectiveSpace.affineChart k x))
    rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply,
      (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hx)]
  -- Step 3: `φ.symm` is `C^ω` (holomorphic).
  have hφ_symm_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω φ.symm := by
    intro q
    let p : TauCeti.ComplexProjectiveSpace n := φ.symm q
    obtain ⟨k, hpk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
    have hchart_symm : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart k).symm
        (TauCeti.ComplexProjectiveSpace.affineChart k p) :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm k ω) _
    have hcomp_at : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (fun x : ComplexPoint Pn ↦ TauCeti.ComplexProjectiveSpace.affineChart k (φ.symm x)) q := by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · have hc1 : ContinuousAt (TauCeti.ComplexProjectiveSpace.affineChart k) (φ.symm q) :=
          (TauCeti.ComplexProjectiveSpace.affineChart k).continuousAt (by simpa using hpk)
        exact hc1.comp φ.symm.continuous.continuousAt
      · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          modelWithCornersSelf_coe, Set.range_id, Function.id_comp]
        rw [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
        change ContDiffWithinAt ℂ ω
          (fun w : Fin n → ℂ ↦ TauCeti.ComplexProjectiveSpace.affineChart k
            (φ.symm ((ComplexPoint.localChart Pn n q).symm w)))
          Set.univ (ComplexPoint.localChart Pn n q q)
        suffices hAnal : AnalyticAt ℂ
            (fun w : Fin n → ℂ ↦
              TauCeti.ComplexProjectiveSpace.affineChart k
                (φ.symm ((ComplexPoint.localChart Pn n q).symm w)))
            (ComplexPoint.localChart Pn n q q) by
          exact hAnal.contDiffAt.contDiffWithinAt
        refine AnalyticAt.pi fun j ↦ ?_
        let π₂ : Pn.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading n) :=
          Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
            (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n)))
        let ιk := Proj.awayι (ComplexProjectiveSpace.UniversalGrading n)
          (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        have : IsOpenImmersion ιk :=
          Proj.instIsOpenImmersionAwayι (ComplexProjectiveSpace.UniversalGrading n)
            (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        let Uk : Pn.left.Opens := ComplexProjectiveSpace.projectiveSpaceBasicOpen n (MvPolynomial.X k)
        have hrange : ιk ''ᵁ ⊤ =
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k) := by
          simpa [Scheme.Hom.opensRange] using
            Proj.opensRange_awayι (ComplexProjectiveSpace.UniversalGrading n)
              (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        let sSpec : Γ(Spec ↧(HomogeneousLocalization.Away
            (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k)), ⊤) :=
          (Scheme.ΓSpecIso _).inv (ComplexProjectiveSpace.chartCoordinate k (k.succAbove j))
        let sProj : Γ(Proj (ComplexProjectiveSpace.UniversalGrading n),
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k)) :=
          (Proj (ComplexProjectiveSpace.UniversalGrading n)).presheaf.map (eqToHom hrange.symm).op
            ((ιk.appIso ⊤).inv sSpec)
        let skj : Γ(Pn.left, Uk) := π₂.app _ sProj
        have hq_Uk : q ∈ Point.overOpen Uk := by
          let u := TauCeti.ComplexProjectiveSpace.affineChart k p
          have hp_eq : q = φ (TauCeti.ComplexProjectiveSpace.affineParam k u) := by
            rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply,
              (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hpk)]
            exact (φ.apply_symm_apply q).symm
          rw [hp_eq]
          have hv_ne : (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) ≠ 0 := by
            intro h; have h1 := congrFun h k; simp at h1
          have hvk : ComplexProjectiveSpace.coordinateEvaluationHom
              (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) (MvPolynomial.X k) ≠ 0 := by simp
          have hvec : φ (TauCeti.ComplexProjectiveSpace.affineParam k u) =
              ComplexProjectiveSpace.vectorToComplexPoint (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) hv_ne := by
            rw [hφ_affineParam k u]
            have hvk' : Fin.insertNth (α := fun _ ↦ ℂ) k 1 u k ≠ 0 := by simp
            have hrat : ComplexProjectiveSpace.vectorChartRatios k
                ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 u, hvk'⟩ =
                Fin.insertNth (α := fun _ ↦ ℂ) k 1 u := by
              simp [ComplexProjectiveSpace.vectorChartRatios]
            simpa [ComplexProjectiveSpace.vectorChartToAffinePoint, hrat] using
              ComplexProjectiveSpace.chartVectorToComplexPoint_eq k
                ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 u, hvk'⟩
          rw [hvec]
          exact ComplexProjectiveSpace.vectorToComplexPoint_mem_projectiveSpaceBasicOpen
            _ hv_ne (MvPolynomial.X k) zero_lt_one (MvPolynomial.isHomogeneous_X _ k) hvk
        have heval_eq : ∀ x : ComplexPoint Pn, x ∈ Point.overOpen Uk →
            Point.evaluate Uk skj x =
              TauCeti.ComplexProjectiveSpace.affineChart k (φ.symm x) j := by
          intro x hxUk
          have hx_aff : φ.symm x ∈ TauCeti.ComplexProjectiveSpace.affineOpen k := by
            obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (φ.symm x)
            rw [← hv, TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff]
            intro hvk0
            have hv_ne : WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 :=
              (WithLp.ofLp_eq_zero 2).not.2 (ne_zero_of_mem_sphere one_ne_zero v)
            have hx_vec : x = ComplexProjectiveSpace.vectorToComplexPoint
                (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) hv_ne := by
              have := congrArg φ hv
              rw [φ.apply_symm_apply] at this
              rw [← this]
              change ComplexProjectiveSpace.projectivizationToComplexPoint
                (hProj (TauCeti.ComplexProjectiveSpace.mk n v)) = _
              dsimp only [hProj]
              rw [TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk,
                ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
            rw [hx_vec] at hxUk
            have hmem : IsLocalRing.closedPoint ℂ ∈
                ComplexProjectiveSpace.chartIntegralProj
                  (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) hv_ne ⁻¹ᵁ
                  Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k) := by
              have hxUk' : ((ComplexProjectiveSpace.vectorToProjectiveSpace
                  (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) hv_ne) ≫ π₂)
                  (IsLocalRing.closedPoint ℂ) ∈
                  Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k) :=
                hxUk
              rwa [ComplexProjectiveSpace.vectorToProjectiveSpace_toProj] at hxUk'
            rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen _ hv_ne
              (MvPolynomial.X k) zero_lt_one (MvPolynomial.isHomogeneous_X _ k),
              ComplexProjectiveSpace.coordinateEvaluationHom_X] at hmem
            simp only [hvk0, ↓reduceIte] at hmem
            exact hmem
          let u := TauCeti.ComplexProjectiveSpace.affineChart k (φ.symm x)
          have hx_param : x = φ (TauCeti.ComplexProjectiveSpace.affineParam k u) := by
            rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply,
              (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hx_aff)]
            exact (φ.apply_symm_apply x).symm
          change Point.evaluate Uk skj x = u j
          rw [hx_param, hφ_affineParam k u]
          let fk : Over.mk (ComplexPoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ) ⟶ Pn :=
            Over.homMk (ComplexProjectiveSpace.chartAffineToProjectiveSpace k)
              (ComplexProjectiveSpace.chartAffineToProjectiveSpace_over k)
          change Point.evaluate Uk skj
            (Point.map fk ((ComplexPoint.affineSpaceEquiv (Fin (n + 1))).symm
              (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u))) = u j
          rw [Point.evaluate_map fk Uk skj]
          have hpre : fk.left ⁻¹ᵁ Uk = ⊤ := by
            change (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂) ⁻¹ᵁ
              Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k) = ⊤
            rw [ComplexProjectiveSpace.chartAffineToProjectiveSpace_toProj,
              ComplexProjectiveSpace.chartAffineToProj, ← hrange]
            rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
            have htop : ιk ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              ext y; simp [Scheme.Hom.opensRange]
            rw [htop]
            rfl
          rw [ComplexPoint.evaluate_eq hpre, ComplexPoint.evaluate_top_eq_appTop]
          have hsec :
              (Over.mk (ComplexPoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)).left.presheaf.map
                (eqToHom hpre.symm).op (fk.left.app Uk skj) =
              AffineSpace.coord (Spec ↧ℂ) (k.succAbove j) := by
            let gA : ComplexPoint.complexAffineSpace (Fin (n + 1)) ⟶
                Spec ↧(HomogeneousLocalization.Away
                  (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k)) :=
              (AffineSpace.SpecIso (Fin (n + 1)) ↧ℂ).hom ≫
                Spec.map (CommRingCat.ofHom (ComplexProjectiveSpace.chartAwayPolynomialHom k))
            have hcomp : ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂ = gA ≫ ιk :=
              ComplexProjectiveSpace.chartAffineToProjectiveSpace_toProj k
            have htop : ιk ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              ext y; simp
            have htop_gA : (gA ≫ ιk) ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              rw [Scheme.Hom.comp_preimage, htop]; rfl
            have hpre' : (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂) ⁻¹ᵁ
                Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k) = ⊤ :=
              hpre
            have hproj_eq :
                (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map (eqToHom hpre'.symm).op
                  ((ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                    (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k))
                    sProj) =
                gA.appTop sSpec := by
              have hmor :
                  (ιk.appIso ⊤).inv ≫
                    (Proj (ComplexProjectiveSpace.UniversalGrading n)).presheaf.map
                      (eqToHom hrange.symm).op ≫
                    (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                      (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n)
                        (MvPolynomial.X k)) ≫
                    (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map
                      (eqToHom hpre'.symm).op =
                  gA.appTop := by
                calc
                  (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading n)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map
                        (eqToHom hpre'.symm).op
                    = (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading n)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      (gA ≫ ιk).app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map
                        (eqToHom (by rw [← hcomp]; exact hpre'.symm)).op := by
                          rw [Scheme.Hom.congr_app hcomp]
                          simp only [Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans]
                  _ = (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading n)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      ιk.app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n)
                          (MvPolynomial.X k)) ≫
                      gA.app
                        (ιk ⁻¹ᵁ Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map
                        (eqToHom (hpre'.symm.trans (by rw [hcomp, Scheme.Hom.comp_preimage]))).op := rfl
                  _ = gA.appTop := by
                      rw [ιk.naturality_assoc, Scheme.Hom.appIso_inv_app_assoc,
                        ← Functor.map_comp_assoc, gA.naturality_assoc, ← Functor.map_comp]
                      change gA.appTop ≫
                        (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map _ = gA.appTop
                      refine (congrArg
                        (gA.appTop ≫
                          (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map ·)
                        (Subsingleton.elim _ (𝟙 _))).trans ?_
                      rw [CategoryTheory.Functor.map_id, Category.comp_id]
              simpa only [sProj, CategoryTheory.comp_apply] using
                ConcreteCategory.congr_hom hmor sSpec
            change (ComplexPoint.complexAffineSpace (Fin (n + 1))).presheaf.map (eqToHom hpre'.symm).op
              ((ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k))
                sProj) = AffineSpace.coord (Spec ↧ℂ) (k.succAbove j)
            rw [hproj_eq]
            dsimp only [gA, sSpec]
            rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
            have hspec : (Spec.map (CommRingCat.ofHom
                (ComplexProjectiveSpace.chartAwayPolynomialHom k))).appTop
                ((Scheme.ΓSpecIso _).inv (ComplexProjectiveSpace.chartCoordinate k (k.succAbove j))) =
                (Scheme.ΓSpecIso ↧(MvPolynomial (Fin (n + 1)) ℂ)).inv
                  (MvPolynomial.X (k.succAbove j)) := by
              have hnat := ConcreteCategory.congr_hom
                (Scheme.ΓSpecIso_inv_naturality
                  (CommRingCat.ofHom (ComplexProjectiveSpace.chartAwayPolynomialHom k)))
                (ComplexProjectiveSpace.chartCoordinate k (k.succAbove j))
              simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom,
                ComplexProjectiveSpace.chartAwayPolynomialHom_chartCoordinate,
                Fin.succAbove_ne, ↓reduceIte] at hnat
              exact hnat.symm
            rw [hspec, ComplexPoint.SpecIso_hom_appTop_X]
          rw [hsec]
          rw [← ComplexPoint.affineSpaceEquiv_apply (Fin (n + 1)), Equiv.apply_symm_apply]
          simp
        have hq_src : q ∈ (ComplexPoint.localChart Pn n q).source :=
          ComplexPoint.mem_localChart_source Pn n q
        have hq_tgt : ComplexPoint.localChart Pn n q q ∈ (ComplexPoint.localChart Pn n q).target :=
          (ComplexPoint.localChart Pn n q).map_source hq_src
        have hsymm_q : (ComplexPoint.localChart Pn n q).symm (ComplexPoint.localChart Pn n q q) = q :=
          (ComplexPoint.localChart Pn n q).left_inv hq_src
        have heval_an : AnalyticAt ℂ
            (fun w ↦ Point.evaluate Uk skj ((ComplexPoint.localChart Pn n q).symm w))
            (ComplexPoint.localChart Pn n q q) :=
          ComplexPoint.analyticAt_localChart_symm_evaluate Pn n q hq_tgt Uk skj
            (by rwa [hsymm_q])
        apply heval_an.congr
        have hcont : ContinuousAt (ComplexPoint.localChart Pn n q).symm
            (ComplexPoint.localChart Pn n q q) :=
          (ComplexPoint.localChart Pn n q).continuousAt_symm hq_tgt
        have hnbd : (ComplexPoint.localChart Pn n q).symm ⁻¹' Point.overOpen Uk ∈
            nhds (ComplexPoint.localChart Pn n q q) :=
          hcont ((Point.isOpen_overOpen Uk).mem_nhds (by rwa [hsymm_q]))
        filter_upwards [hnbd] with w hw
        exact heval_eq ((ComplexPoint.localChart Pn n q).symm w) hw
    have hcomp := hchart_symm.comp q hcomp_at
    apply hcomp.congr_of_eventuallyEq
    have hnbd : φ.symm ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen k ∈ nhds q :=
      φ.symm.continuous.continuousAt ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hpk)
    filter_upwards [hnbd] with x hx
    exact ((TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hx)).symm
  let e : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (ComplexPoint Pn) (TauCeti.ComplexProjectiveSpace n) ω :=
    { toEquiv := φ.symm.toEquiv
      contMDiff_toFun := hφ_symm_smooth
      contMDiff_invFun := hφ_smooth }
  refine ⟨n, e ∘ Point.map i, ?_, ?_, ?_⟩
  · have hImm : Manifold.IsImmersion 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (e ∘ Point.map i) :=
      hEmb.isImmersion.comp_diffeomorph e
    exact hImm.contMDiff.mdifferentiable (by simp)
  · exact hEmb.isImmersion.comp_diffeomorph e
  · exact e.toHomeomorph.isClosedEmbedding.comp hClosed

end HodgeAtoms

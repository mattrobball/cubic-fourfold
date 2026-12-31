module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import TauCeti.Geometry.Manifold.PullbackGroupoid
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Oka.Polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Chart local classes are preserved by the canonical projectivization map. -/
@[blueprint "projective_fundamental_class_comparison_local_images_transport"]
theorem projectiveFundamentalClassComparisonTransport :
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let M : Type := Projectivization ℂ (Fin 6 → ℂ)
    letI : ChartedSpace (Fin 5 → ℂ) M := Projectivization.instChartedSpace
    letI : T2Space M := Projectivization.instT2Space
    let pToCP : TopCat.of M ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5)⟩
    ∀ (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 10).obj Z).obj (TopCat.of M)),
      (∀ (y : M) (ψ : OpenPartialHomeomorph M (Fin 5 → ℂ)),
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω M → ∀ hy : y ∈ ψ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) 10).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom c) =
              chartLocalClass 5 ψ y hy) →
      ∀ (x : X) (φ : OpenPartialHomeomorph X (Fin 5 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω X → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 10).hom
            ((TauCeti.uliftIntHomologyIso T 10).hom
              ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 10).obj Z).map pToCP).hom c)) =
                chartLocalClass 5 φ x hx := by
  intro P5 X T Z M pToCP c hc x φ hφ hx
  letI : SmoothOfRelativeDimension 5 P5.hom :=
    projective_space_smooth_relative_dimension 5
  letI : ChartedSpace (Fin 5 → ℂ) M := Projectivization.instChartedSpace
  letI : T2Space M := Projectivization.instT2Space
  haveI : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M := Projectivization.instIsManifold ω
  have hcont : Continuous
      (ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5)) :=
    ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
  have hinj := projectivization_injective 5
  have hsurj := ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 5)
  let h : M ≃ₜ X :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
  have hId : ∀ (k : Fin 6) (z : Fin 5 → ℂ),
      h ((Projectivization.affineChart (K := ℂ) k).symm z) =
        ComplexProjectiveSpace.chartAffineComplexPointMap k
          ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm
            (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)) := by
    intro k z
    rw [Projectivization.affineChart_symm_apply]
    change ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5)
        (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)
          (Fin.insertNth_one_ne_zero k z)) = _
    rw [ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    have hvk : (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) k ≠ 0 := by simp
    have hrat : ComplexProjectiveSpace.vectorChartRatios k
        ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 z, hvk⟩ =
        Fin.insertNth (α := fun _ ↦ ℂ) k 1 z := by
      simp [ComplexProjectiveSpace.vectorChartRatios]
    have hchart := ComplexProjectiveSpace.chartVectorToComplexPoint_eq k
      ⟨Fin.insertNth (α := fun _ ↦ ℂ) k 1 z, hvk⟩
    simpa [ComplexProjectiveSpace.vectorChartToAffinePoint, hrat] using hchart.symm
  have hSmooth : ContMDiff 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω h := by
    intro p
    obtain ⟨k, hpk⟩ := Projectivization.exists_mem_affineOpen p
    let z₀ : Fin 5 → ℂ := Projectivization.affineChart (K := ℂ) k p
    have hchart_at : ContMDiffAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
        (Projectivization.affineChart (K := ℂ) k) p :=
      (Projectivization.contMDiffOn_affineChart k ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen k).mem_nhds hpk)
    have hps : p ∈ (Projectivization.affineChart (K := ℂ) k).source := by
      rw [Projectivization.affineChart_source]
      exact hpk
    have h_z0 : h ((Projectivization.affineChart (K := ℂ) k).symm z₀) = h p := by
      rw [(Projectivization.affineChart (K := ℂ) k).left_inv hps]
    have hcomp_at : ContMDiffAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
        (fun z : Fin 5 → ℂ ↦ h ((Projectivization.affineChart (K := ℂ) k).symm z)) z₀ := by
      rw [contMDiffAt_iff]
      refine ⟨(h.continuous.comp (Projectivization.continuous_affineChart_symm k)).continuousAt, ?_⟩
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        modelWithCornersSelf_coe, Set.range_id, Function.comp_id, id_eq]
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
      change ContDiffWithinAt ℂ ω
        (fun z : Fin 5 → ℂ ↦ ComplexPoint.localChart P5 5
          (h ((Projectivization.affineChart (K := ℂ) k).symm z₀))
          (h ((Projectivization.affineChart (K := ℂ) k).symm z))) Set.univ z₀
      rw [h_z0]
      suffices hAnal : AnalyticAt ℂ
          (fun z : Fin 5 → ℂ ↦
            ComplexPoint.localChart P5 5 (h p)
              (h ((Projectivization.affineChart (K := ℂ) k).symm z))) z₀ by
        exact hAnal.contDiffAt.contDiffWithinAt
      refine AnalyticAt.pi fun j ↦ ?_
      let ins : (Fin 5 → ℂ) → (Fin 6 → ℂ) :=
        fun z ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z
      let D := ComplexPoint.localEtaleCoordinates P5 5 (h p)
      let V : P5.left.Opens := D.ambientCoordinateOpen
      let s : Γ(P5.left, V) := D.ambientCoordinateSection j
      let fk : Over.mk (ComplexPoint.complexAffineSpace (Fin 6) ↘ Spec ↧ℂ) ⟶ P5 :=
        Over.homMk (ComplexProjectiveSpace.chartAffineToProjectiveSpace k)
          (ComplexProjectiveSpace.chartAffineToProjectiveSpace_over k)
      let W : (ComplexPoint.complexAffineSpace (Fin 6)).Opens := fk.left ⁻¹ᵁ V
      let t : Γ(ComplexPoint.complexAffineSpace (Fin 6), W) := fk.left.app V s
      have hp_src : h p ∈ (ComplexPoint.localChart P5 5 (h p)).source :=
        ComplexPoint.mem_localChart_source P5 5 (h p)
      have hp_V : h p ∈ Point.overOpen V := by
        have hmem := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
          P5 5 (h p) (h p) hp_src
        simpa only [V, D, LocalEtaleCoordinates.ambientCoordinateOpen,
          Scheme.Opens.ι_image_top] using hmem
      have hz0_W : (ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z₀) ∈ Point.overOpen W := by
        rw [← Point.mem_overOpen_map_iff fk]
        change ComplexProjectiveSpace.chartAffineComplexPointMap k
          ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z₀)) ∈ Point.overOpen V
        rw [← hId k z₀, h_z0]
        exact hp_V
      have hz0_W' : ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z₀)).underlying ∈
          (W : Set (ComplexPoint.complexAffineSpace (Fin 6))) := hz0_W
      obtain ⟨g, hgW, hz0_g⟩ :=
        (isAffineOpen_top (ComplexPoint.complexAffineSpace (Fin 6))).exists_basicOpen_le
          ⟨((ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z₀)).underlying, hz0_W'⟩ trivial
      let t' : Γ(ComplexPoint.complexAffineSpace (Fin 6),
          (ComplexPoint.complexAffineSpace (Fin 6)).basicOpen g) :=
        (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map (homOfLE hgW).op t
      obtain ⟨m, a, hdiv⟩ := Point.exists_evaluate_basicOpen_eq_div
        (X := Over.mk (ComplexPoint.complexAffineSpace (Fin 6) ↘ Spec ↧ℂ))
        (isAffineOpen_top (ComplexPoint.complexAffineSpace (Fin 6))) g t'
      have hins_an : AnalyticAt ℂ ins z₀ := by
        refine AnalyticAt.pi fun l ↦ ?_
        induction l using k.succAboveCases with
        | x =>
          simp only [Fin.insertNth_apply_same]
          exact analyticAt_const
        | p l =>
          simp only [Fin.insertNth_apply_succAbove]
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ↦ ℂ) l).analyticAt z₀
      have ha_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a)) z₀ :=
        (MvPolynomial.analyticAt_eval (ComplexPoint.affineGlobalPolynomial a) (ins z₀)).comp hins_an
      have hg_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g)) z₀ :=
        (MvPolynomial.analyticAt_eval (ComplexPoint.affineGlobalPolynomial g) (ins z₀)).comp hins_an
      have hg_ne : MvPolynomial.eval (ins z₀) (ComplexPoint.affineGlobalPolynomial g) ≠ 0 := by
        rw [← ComplexPoint.evaluate_affineSpaceEquiv_symm_top g (ins z₀)]
        exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
          (X := Over.mk (ComplexPoint.complexAffineSpace (Fin 6) ↘ Spec ↧ℂ))
          (U := ⊤) g _ trivial).mp hz0_g
      have hrat_an : AnalyticAt ℂ
          (fun z ↦ MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a) /
            MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g) ^ m) z₀ :=
        ha_an.div (hg_an.pow m) (pow_ne_zero m hg_ne)
      apply hrat_an.congr
      have hcont1 : ContinuousAt
          (fun z ↦ h ((Projectivization.affineChart (K := ℂ) k).symm z)) z₀ :=
        (h.continuous.comp (Projectivization.continuous_affineChart_symm k)).continuousAt
      have hnbd1 : (fun z ↦ h ((Projectivization.affineChart (K := ℂ) k).symm z)) ⁻¹'
          (ComplexPoint.localChart P5 5 (h p)).source ∈ nhds z₀ :=
        hcont1 ((ComplexPoint.localChart P5 5 (h p)).open_source.mem_nhds (by
          change h ((Projectivization.affineChart (K := ℂ) k).symm z₀) ∈ _
          rw [h_z0]
          exact hp_src))
      have hcont2 : ContinuousAt
          (fun z ↦ (ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z)) z₀ :=
        ((ComplexPoint.affineSpaceHomeomorph (Fin 6)).symm.continuous.comp
          (continuous_const.finInsertNth k continuous_id)).continuousAt
      have hnbd2 : (fun z ↦ (ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z)) ⁻¹'
          Point.overOpen ((ComplexPoint.complexAffineSpace (Fin 6)).basicOpen g) ∈ nhds z₀ :=
        hcont2 ((Point.isOpen_overOpen _).mem_nhds hz0_g)
      filter_upwards [hnbd1, hnbd2] with z hz1 hz2
      rw [ComplexPoint.localChart_apply_component_eq_evaluate P5 5 (h p) _ hz1 j]
      dsimp only
      rw [hId k z]
      change MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial a) /
        MvPolynomial.eval (ins z) (ComplexPoint.affineGlobalPolynomial g) ^ m =
        Point.evaluate V s (Point.map fk ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z)))
      have hz2' : (ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z) ∈
          Point.overOpen ((ComplexPoint.complexAffineSpace (Fin 6)).basicOpen g) := hz2
      have hdiv_z := hdiv ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm (ins z)) hz2'
      dsimp only [t', Over.mk_left] at hdiv_z
      rw [Point.evaluate_map fk V s, Point.evaluate_res hgW t _ hz2']
      dsimp only [Over.mk_left]
      rw [hdiv_z, ComplexPoint.evaluate_affineSpaceEquiv_symm_top,
        ComplexPoint.evaluate_affineSpaceEquiv_symm_top]
    have hcomp := hcomp_at.comp p hchart_at
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(Projectivization.isOpen_affineOpen k).mem_nhds hpk] with x hx
    change h x = h ((Projectivization.affineChart (K := ℂ) k).symm
      (Projectivization.affineChart (K := ℂ) k x))
    rw [(Projectivization.affineChart (K := ℂ) k).left_inv (by
      rw [Projectivization.affineChart_source]
      exact hx)]
  have hSymmSmooth : ContMDiff 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω h.symm := by
    intro q
    let p : M := h.symm q
    obtain ⟨k, hpk⟩ := Projectivization.exists_mem_affineOpen p
    have hps : p ∈ (Projectivization.affineChart (K := ℂ) k).source := by
      rw [Projectivization.affineChart_source]
      exact hpk
    have hchart_symm : ContMDiffAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
        (Projectivization.affineChart (K := ℂ) k).symm
        (Projectivization.affineChart (K := ℂ) k p) :=
      (Projectivization.contMDiff_affineChart_symm k ω)
        (Projectivization.affineChart (K := ℂ) k p)
    have hcomp_at : ContMDiffAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
        (fun x : X ↦ Projectivization.affineChart (K := ℂ) k (h.symm x)) q := by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · exact ((Projectivization.continuousOn_affineChart k).continuousAt
            ((Projectivization.isOpen_affineOpen k).mem_nhds
              (show h.symm q ∈ Projectivization.affineOpen (K := ℂ) k from hpk))).comp
          h.symm.continuous.continuousAt
      · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          modelWithCornersSelf_coe, Set.range_id, Function.id_comp]
        rw [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
        change ContDiffWithinAt ℂ ω
          (fun w : Fin 5 → ℂ ↦ Projectivization.affineChart (K := ℂ) k
            (h.symm ((ComplexPoint.localChart P5 5 q).symm w)))
          Set.univ (ComplexPoint.localChart P5 5 q q)
        suffices hAnal : AnalyticAt ℂ
            (fun w : Fin 5 → ℂ ↦
              Projectivization.affineChart (K := ℂ) k
                (h.symm ((ComplexPoint.localChart P5 5 q).symm w)))
            (ComplexPoint.localChart P5 5 q q) by
          exact hAnal.contDiffAt.contDiffWithinAt
        refine AnalyticAt.pi fun j ↦ ?_
        let π₂ : P5.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading 5) :=
          Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
            (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading 5)))
        let ιk := Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
          (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        have : IsOpenImmersion ιk :=
          Proj.instIsOpenImmersionAwayι (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        let Uk : P5.left.Opens :=
          ComplexProjectiveSpace.projectiveSpaceBasicOpen 5 (MvPolynomial.X k)
        have hrange : ιk ''ᵁ ⊤ =
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k) := by
          simpa [Scheme.Hom.opensRange] using
            Proj.opensRange_awayι (ComplexProjectiveSpace.UniversalGrading 5)
              (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) zero_lt_one
        let sSpec : Γ(Spec ↧(HomogeneousLocalization.Away
            (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k)), ⊤) :=
          (Scheme.ΓSpecIso _).inv (ComplexProjectiveSpace.chartCoordinate k (k.succAbove j))
        let sProj : Γ(Proj (ComplexProjectiveSpace.UniversalGrading 5),
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k)) :=
          (Proj (ComplexProjectiveSpace.UniversalGrading 5)).presheaf.map (eqToHom hrange.symm).op
            ((ιk.appIso ⊤).inv sSpec)
        let skj : Γ(P5.left, Uk) := π₂.app _ sProj
        have hq_Uk : q ∈ Point.overOpen Uk := by
          let u := Projectivization.affineChart (K := ℂ) k p
          have hp_eq : q = h ((Projectivization.affineChart (K := ℂ) k).symm u) := by
            rw [(Projectivization.affineChart (K := ℂ) k).left_inv hps]
            exact (h.apply_symm_apply q).symm
          rw [hp_eq]
          have hv_ne : (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) ≠ 0 :=
            Fin.insertNth_one_ne_zero k u
          have hvk : ComplexProjectiveSpace.coordinateEvaluationHom
              (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) (MvPolynomial.X k) ≠ 0 := by simp
          have hvec : h ((Projectivization.affineChart (K := ℂ) k).symm u) =
              ComplexProjectiveSpace.vectorToComplexPoint
                (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u) hv_ne := by
            rw [hId k u]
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
        have heval_eq : ∀ x : X, x ∈ Point.overOpen Uk →
            Point.evaluate Uk skj x =
              Projectivization.affineChart (K := ℂ) k (h.symm x) j := by
          intro x hxUk
          have hx_aff : h.symm x ∈ Projectivization.affineOpen (K := ℂ) k := by
            rw [Projectivization.mem_affineOpen_iff]
            intro hvk0
            let y : M := h.symm x
            have hy : h y = x := h.apply_symm_apply x
            have hmk : y = Projectivization.mk ℂ y.rep y.rep_ne_zero :=
              (Projectivization.mk_rep y).symm
            have hx_vec : x =
                ComplexProjectiveSpace.vectorToComplexPoint y.rep y.rep_ne_zero := by
              calc
                x = h y := hy.symm
                _ = h (Projectivization.mk ℂ y.rep y.rep_ne_zero) := congrArg h hmk
                _ = ComplexProjectiveSpace.vectorToComplexPoint y.rep y.rep_ne_zero := by
                    change ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5)
                        (Projectivization.mk ℂ y.rep y.rep_ne_zero) = _
                    exact ComplexProjectiveSpace.projectivizationToComplexPoint_mk _ _
            rw [hx_vec] at hxUk
            have hmem : IsLocalRing.closedPoint ℂ ∈
                ComplexProjectiveSpace.chartIntegralProj y.rep y.rep_ne_zero ⁻¹ᵁ
                  Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                    (MvPolynomial.X k) := by
              have hxUk' : ((ComplexProjectiveSpace.vectorToProjectiveSpace
                  y.rep y.rep_ne_zero) ≫ π₂) (IsLocalRing.closedPoint ℂ) ∈
                  Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                    (MvPolynomial.X k) := hxUk
              rwa [ComplexProjectiveSpace.vectorToProjectiveSpace_toProj] at hxUk'
            rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen _ y.rep_ne_zero
              (MvPolynomial.X k) zero_lt_one (MvPolynomial.isHomogeneous_X _ k),
              ComplexProjectiveSpace.coordinateEvaluationHom_X] at hmem
            dsimp only [y] at hmem
            simp only [hvk0, ↓reduceIte] at hmem
            exact hmem
          let u := Projectivization.affineChart (K := ℂ) k (h.symm x)
          have hx_src : h.symm x ∈ (Projectivization.affineChart (K := ℂ) k).source := by
            rw [Projectivization.affineChart_source]
            exact hx_aff
          have hx_param : x = h ((Projectivization.affineChart (K := ℂ) k).symm u) := by
            rw [(Projectivization.affineChart (K := ℂ) k).left_inv hx_src]
            exact (h.apply_symm_apply x).symm
          change Point.evaluate Uk skj x = u j
          rw [hx_param, hId k u]
          let fk : Over.mk (ComplexPoint.complexAffineSpace (Fin 6) ↘ Spec ↧ℂ) ⟶ P5 :=
            Over.homMk (ComplexProjectiveSpace.chartAffineToProjectiveSpace k)
              (ComplexProjectiveSpace.chartAffineToProjectiveSpace_over k)
          change Point.evaluate Uk skj
            (Point.map fk ((ComplexPoint.affineSpaceEquiv (Fin 6)).symm
              (Fin.insertNth (α := fun _ ↦ ℂ) k 1 u))) = u j
          rw [Point.evaluate_map fk Uk skj]
          have hpre : fk.left ⁻¹ᵁ Uk = ⊤ := by
            change (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂) ⁻¹ᵁ
              Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k) = ⊤
            rw [ComplexProjectiveSpace.chartAffineToProjectiveSpace_toProj,
              ComplexProjectiveSpace.chartAffineToProj, ← hrange]
            rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
            have htop : ιk ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              ext y; simp [Scheme.Hom.opensRange]
            rw [htop]
            rfl
          rw [ComplexPoint.evaluate_eq hpre, ComplexPoint.evaluate_top_eq_appTop]
          have hsec :
              (Over.mk (ComplexPoint.complexAffineSpace (Fin 6) ↘ Spec ↧ℂ)).left.presheaf.map
                (eqToHom hpre.symm).op (fk.left.app Uk skj) =
              AffineSpace.coord (Spec ↧ℂ) (k.succAbove j) := by
            let gA : ComplexPoint.complexAffineSpace (Fin 6) ⟶
                Spec ↧(HomogeneousLocalization.Away
                  (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k)) :=
              (AffineSpace.SpecIso (Fin 6) ↧ℂ).hom ≫
                Spec.map (CommRingCat.ofHom (ComplexProjectiveSpace.chartAwayPolynomialHom k))
            have hcomp : ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂ = gA ≫ ιk :=
              ComplexProjectiveSpace.chartAffineToProjectiveSpace_toProj k
            have htop : ιk ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              ext y; simp
            have htop_gA : (gA ≫ ιk) ⁻¹ᵁ (ιk ''ᵁ ⊤) = ⊤ := by
              rw [Scheme.Hom.comp_preimage, htop]; rfl
            have hpre' : (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂) ⁻¹ᵁ
                Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k) = ⊤ :=
              hpre
            have hproj_eq :
                (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map (eqToHom hpre'.symm).op
                  ((ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                    (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k))
                    sProj) =
                gA.appTop sSpec := by
              have hmor :
                  (ιk.appIso ⊤).inv ≫
                    (Proj (ComplexProjectiveSpace.UniversalGrading 5)).presheaf.map
                      (eqToHom hrange.symm).op ≫
                    (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                      (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                        (MvPolynomial.X k)) ≫
                    (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map
                      (eqToHom hpre'.symm).op =
                  gA.appTop := by
                calc
                  (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading 5)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      (ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map
                        (eqToHom hpre'.symm).op
                    = (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading 5)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      (gA ≫ ιk).app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map
                        (eqToHom (by rw [← hcomp]; exact hpre'.symm)).op := by
                          rw [Scheme.Hom.congr_app hcomp]
                          simp only [Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans]
                  _ = (ιk.appIso ⊤).inv ≫
                      (Proj (ComplexProjectiveSpace.UniversalGrading 5)).presheaf.map
                        (eqToHom hrange.symm).op ≫
                      ιk.app
                        (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                          (MvPolynomial.X k)) ≫
                      gA.app
                        (ιk ⁻¹ᵁ Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
                          (MvPolynomial.X k)) ≫
                      (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map
                        (eqToHom (hpre'.symm.trans (by rw [hcomp, Scheme.Hom.comp_preimage]))).op := rfl
                  _ = gA.appTop := by
                      rw [ιk.naturality_assoc, Scheme.Hom.appIso_inv_app_assoc,
                        ← Functor.map_comp_assoc, gA.naturality_assoc, ← Functor.map_comp]
                      change gA.appTop ≫
                        (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map _ = gA.appTop
                      refine (congrArg
                        (gA.appTop ≫
                          (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map ·)
                        (Subsingleton.elim _ (𝟙 _))).trans ?_
                      rw [CategoryTheory.Functor.map_id, Category.comp_id]
              simpa only [sProj, CategoryTheory.comp_apply] using
                ConcreteCategory.congr_hom hmor sSpec
            change (ComplexPoint.complexAffineSpace (Fin 6)).presheaf.map (eqToHom hpre'.symm).op
              ((ComplexProjectiveSpace.chartAffineToProjectiveSpace k ≫ π₂).app
                (Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X k))
                sProj) = AffineSpace.coord (Spec ↧ℂ) (k.succAbove j)
            rw [hproj_eq]
            dsimp only [gA, sSpec]
            rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
            have hspec : (Spec.map (CommRingCat.ofHom
                (ComplexProjectiveSpace.chartAwayPolynomialHom k))).appTop
                ((Scheme.ΓSpecIso _).inv
                  (ComplexProjectiveSpace.chartCoordinate k (k.succAbove j))) =
                (Scheme.ΓSpecIso ↧(MvPolynomial (Fin 6) ℂ)).inv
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
          rw [← ComplexPoint.affineSpaceEquiv_apply (Fin 6), Equiv.apply_symm_apply]
          simp
        have hq_src : q ∈ (ComplexPoint.localChart P5 5 q).source :=
          ComplexPoint.mem_localChart_source P5 5 q
        have hq_tgt : ComplexPoint.localChart P5 5 q q ∈ (ComplexPoint.localChart P5 5 q).target :=
          (ComplexPoint.localChart P5 5 q).map_source hq_src
        have hsymm_q : (ComplexPoint.localChart P5 5 q).symm (ComplexPoint.localChart P5 5 q q) = q :=
          (ComplexPoint.localChart P5 5 q).left_inv hq_src
        have heval_an : AnalyticAt ℂ
            (fun w ↦ Point.evaluate Uk skj ((ComplexPoint.localChart P5 5 q).symm w))
            (ComplexPoint.localChart P5 5 q q) :=
          ComplexPoint.analyticAt_localChart_symm_evaluate P5 5 q hq_tgt Uk skj
            (by rwa [hsymm_q])
        apply heval_an.congr
        have hcont : ContinuousAt (ComplexPoint.localChart P5 5 q).symm
            (ComplexPoint.localChart P5 5 q q) :=
          (ComplexPoint.localChart P5 5 q).continuousAt_symm hq_tgt
        have hnbd : (ComplexPoint.localChart P5 5 q).symm ⁻¹' Point.overOpen Uk ∈
            nhds (ComplexPoint.localChart P5 5 q q) :=
          hcont ((Point.isOpen_overOpen Uk).mem_nhds (by rwa [hsymm_q]))
        filter_upwards [hnbd] with w hw
        exact heval_eq ((ComplexPoint.localChart P5 5 q).symm w) hw
    have hcomp := hchart_symm.comp q hcomp_at
    apply hcomp.congr_of_eventuallyEq
    have hnbd : h.symm ⁻¹' Projectivization.affineOpen (K := ℂ) k ∈ nhds q :=
      h.symm.continuous.continuousAt
        ((Projectivization.isOpen_affineOpen k).mem_nhds hpk)
    filter_upwards [hnbd] with x hx
    exact ((Projectivization.affineChart (K := ℂ) k).left_inv (by
      rw [Projectivization.affineChart_source]
      exact hx)).symm
  let f : Diffeomorph 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) M X ω :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := hSmooth
      contMDiff_invFun := hSymmSmooth }
  have hcoe : (f.toHomeomorph : M → X) = h := rfl
  obtain ⟨y, rfl⟩ := f.toHomeomorph.surjective x
  let ψ : OpenPartialHomeomorph M (Fin 5 → ℂ) :=
    f.toHomeomorph.transOpenPartialHomeomorph φ
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω M :=
    Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas f (le_refl _) hφ
  have hy : y ∈ ψ.source := hx
  let η : Homology ℤ (TopCat.of M) 10 :=
    (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom c
  have hcoef :
      (TauCeti.uliftIntHomologyIso T 10).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 10).obj Z).map pToCP).hom c) =
        homologyMap ℤ 10 pToCP η := by
    have hnat :=
      TauCeti.homologyMap_comp_uliftIntHomologyIso_hom pToCP 10
    rw [show η = (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom c from rfl]
    exact ConcreteCategory.congr_hom hnat c
  have projection_naturality {P Q : TopPair} (p : P ⟶ Q)
      (z : Homology ℤ P.fst 10) :
      relativeHomologyMap ℤ 10 p ((relativeHomologyProjection ℤ P 10).hom z) =
        (relativeHomologyProjection ℤ Q 10).hom
          (homologyMap ℤ 10 (TopPair.Hom.fst p) z) := by
    have hπ := (CategoryTheory.Limits.coker.π (C := ChainCategory ℤ)).naturality
      ((chainPairFunctor ℤ).map p)
    change singularChainComplexMap ℤ (TopPair.Hom.fst p) ≫ relativeChainProjection ℤ Q =
      relativeChainProjection ℤ P ≫ (relativeChainFunctor ℤ).map p at hπ
    change ((HomologicalComplex.homologyMap (relativeChainProjection ℤ P) 10 ≫
      HomologicalComplex.homologyMap ((relativeChainFunctor ℤ).map p) 10).hom) z =
      ((HomologicalComplex.homologyMap (singularChainComplexMap ℤ (TopPair.Hom.fst p)) 10 ≫
      HomologicalComplex.homologyMap (relativeChainProjection ℤ Q) 10).hom) z
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hπ]
  let pairMap : pointComplementPair y ⟶ pointComplementPair (f y) :=
    TopPair.ofSubsetHom (TopCat.ofHom f.toHomeomorph.toContinuousMap)
      (fun _ hz he => hz (f.injective he))
  have hpair_fst : TopPair.Hom.fst pairMap = TopCat.ofHom f.toHomeomorph.toContinuousMap := rfl
  have hpush_eq : pToCP = TopCat.ofHom f.toHomeomorph.toContinuousMap := by
    rfl
  have htransport :
      relativeHomologyMap ℤ 10 pairMap (chartLocalClass 5 ψ y hy) =
        chartLocalClass 5 φ (f y) hx := by
    simp only [chartLocalClass]
    repeat rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp]
    apply DFunLike.congr_fun
    apply congrArg (relativeHomologyMap ℤ 10)
    apply MorphismProperty.Arrow.Hom.ext
    · ext w
      apply Subtype.ext
      change f (f.symm (φ.symm w.1.1)) = φ.symm w.1.1
      exact f.apply_symm_apply _
    · ext w
      change f (f.symm (φ.symm w.1)) = φ.symm w.1
      exact f.apply_symm_apply _
  calc
    (relativeHomologyProjection ℤ (pointComplementPair (f y)) 10).hom
        ((TauCeti.uliftIntHomologyIso T 10).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 10).obj Z).map pToCP).hom c))
      = (relativeHomologyProjection ℤ (pointComplementPair (f y)) 10).hom
          (homologyMap ℤ 10 pToCP η) := by
        rw [hcoef]
    _ = (relativeHomologyProjection ℤ (pointComplementPair (f y)) 10).hom
          (homologyMap ℤ 10 (TopPair.Hom.fst pairMap) η) := by
        rw [hpair_fst, hpush_eq]
        rfl
    _ = relativeHomologyMap ℤ 10 pairMap
          ((relativeHomologyProjection ℤ (pointComplementPair y) 10).hom η) := by
        exact (projection_naturality pairMap η).symm
    _ = relativeHomologyMap ℤ 10 pairMap (chartLocalClass 5 ψ y hy) := by
        rw [hc y ψ hψ hy]
    _ = chartLocalClass 5 φ (f y) hx := htransport

end HodgeAtoms

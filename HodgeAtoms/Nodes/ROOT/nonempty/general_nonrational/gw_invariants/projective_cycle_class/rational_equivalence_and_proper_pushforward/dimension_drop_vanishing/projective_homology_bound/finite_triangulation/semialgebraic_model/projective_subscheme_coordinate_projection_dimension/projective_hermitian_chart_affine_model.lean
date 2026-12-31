module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_projective_embedding
public import Mathlib.RingTheory.Nullstellensatz
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_embedding_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Ideal.Quotient

namespace HodgeAtoms

/-- A standard-chart piece of a projective subscheme's Hermitian image is locally closed
and homeomorphic to the real coordinates of an affine complex zero locus. -/
@[blueprint "projective_hermitian_chart_affine_model"]
theorem projective_hermitian_chart_affine_model (n : ℕ) (W : Over (Spec (CommRingCat.of ℂ)))
    (j : W ⟶ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))
    [IsClosedImmersion j.left] (d : ℕ) (hd : topologicalKrullDim W.left ≤ d)
    (i : Fin (n + 1)) :
    let e : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ≃
        (Fin (n + 1) × Fin (n + 1) × Bool) := Fintype.equivFin _ |>.symm
    let A := (fun (x : Point ℂ W) k => hermitianProjectiveEmbedding n (Point.map j x) (e k)) ''
      {x | Point.map j x ∈ Set.range (ComplexProjectiveSpace.chartAffineComplexPointMap i)}
    IsLocallyClosed A ∧
      ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
        ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ≤ d ∧
        Nonempty (A ≃ₜ ((fun x : Fin n → ℂ =>
          Fin.append (fun k => (x k).re) (fun k => (x k).im)) '' MvPolynomial.zeroLocus ℂ I)) := by
  classical
  extract_lets e A
  -- Part 1: `A` is locally closed
  let S : Set (Point ℂ W) :=
    {x | Point.map j x ∈ Set.range (ComplexProjectiveSpace.chartAffineComplexPointMap i)}
  let φ : Point ℂ W → (Fin (n + 1) × Fin (n + 1) × Bool → ℝ) :=
    fun x => hermitianProjectiveEmbedding n (Point.map j x)
  let θ :=
    (Homeomorph.piCongrLeft (Y := fun _ : Fin (n + 1) × Fin (n + 1) × Bool => ℝ) e).symm
  have hφ : Topology.IsClosedEmbedding φ := by
    have hHerm : Topology.IsEmbedding (hermitianProjectiveEmbedding n) :=
      hermitianProjectiveEmbedding_isEmbedding n
    have hHermClosed : Topology.IsClosedEmbedding (hermitianProjectiveEmbedding n) :=
      hHerm.continuous.isClosedEmbedding hHerm.injective
    exact hHermClosed.comp (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j)
  have hψ : Topology.IsClosedEmbedding (θ ∘ φ) := θ.isClosedEmbedding.comp hφ
  let : GradedRing (ComplexProjectiveSpace.UniversalGrading n) :=
    MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ULift ℤ)
  let r : ComplexProjectiveSpace.UniversalRing n := MvPolynomial.X i
  let sndProj : ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) ⟶
      Proj (ComplexProjectiveSpace.UniversalGrading n) :=
    Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
      (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n)))
  let U := ComplexProjectiveSpace.projectiveSpaceBasicOpen n r
  have hrange :
      Set.range (ComplexProjectiveSpace.chartAffineComplexPointMap i) = Point.overOpen U := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      unfold ComplexProjectiveSpace.chartAffineComplexPointMap
      rw [Point.mem_overOpen_map_iff]
      have hpre : ComplexProjectiveSpace.chartAffineToProjectiveSpace i ⁻¹ᵁ U = ⊤ := by
        have hU : U = sndProj ⁻¹ᵁ Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r :=
          rfl
        rw [hU, ← Scheme.Hom.comp_preimage,
          show ComplexProjectiveSpace.chartAffineToProjectiveSpace i ≫ sndProj =
            ComplexProjectiveSpace.chartAffineToProj i from
            ComplexProjectiveSpace.chartAffineToProjectiveSpace_toProj i]
        have haway : Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) r
            (MvPolynomial.isHomogeneous_X _ _) zero_lt_one ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r = ⊤ := by
          apply eq_top_iff.mpr
          intro x _
          change Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) r
              (MvPolynomial.isHomogeneous_X _ _) zero_lt_one x ∈
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r
          rw [← Proj.opensRange_awayι (ComplexProjectiveSpace.UniversalGrading n) r
            (MvPolynomial.isHomogeneous_X _ _) zero_lt_one]
          exact ⟨x, rfl⟩
        rw [show ComplexProjectiveSpace.chartAffineToProj i =
            (AffineSpace.SpecIso (Fin (n + 1)) (CommRingCat.of ℂ)).hom ≫
              Spec.map (CommRingCat.ofHom (ComplexProjectiveSpace.chartAwayPolynomialHom i)) ≫
              Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) r
                (MvPolynomial.isHomogeneous_X _ _) zero_lt_one from rfl]
        simp only [Scheme.Hom.comp_preimage, haway, Scheme.Hom.preimage_top]
      simp [hpre, Point.overOpen]
    · intro hp
      obtain ⟨v, hv⟩ := ComplexProjectiveSpace.surjective_vectorToComplexPoint p
      have hi : v.1 i ≠ 0 := by
        have hpU : ComplexProjectiveSpace.vectorToComplexPoint v.1 v.2 ∈ Point.overOpen U := by
          simpa [hv] using hp
        change (ComplexProjectiveSpace.vectorToProjectiveSpace v.1 v.2 ≫ sndProj)
            (IsLocalRing.closedPoint ℂ) ∈
          Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r at hpU
        rw [show ComplexProjectiveSpace.vectorToProjectiveSpace v.1 v.2 ≫ sndProj =
            ComplexProjectiveSpace.chartIntegralProj v.1 v.2 from
          ComplexProjectiveSpace.vectorToProjectiveSpace_toProj v.1 v.2] at hpU
        change IsLocalRing.closedPoint ℂ ∈
          ComplexProjectiveSpace.chartIntegralProj v.1 v.2 ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r at hpU
        rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen v.1 v.2 r
          zero_lt_one (MvPolynomial.isHomogeneous_X _ _)] at hpU
        rw [show ComplexProjectiveSpace.coordinateEvaluationHom v.1 r = v.1 i by
          simp [r]] at hpU
        by_contra h0
        simp [h0] at hpU
        exact hpU
      refine ⟨ComplexProjectiveSpace.vectorChartToAffinePoint i ⟨v.1, hi⟩, ?_⟩
      rw [ComplexProjectiveSpace.chartVectorToComplexPoint_eq i ⟨v.1, hi⟩, ← hv]
  have hSopen : IsOpen S := by
    have hSdef : S = Point.map j ⁻¹' Point.overOpen U := by
      ext x
      simp [S, hrange]
    rw [hSdef]
    exact (Point.isOpen_overOpen (X := Over.mk
      (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) U).preimage
      (Point.continuous_map j)
  have hloc : IsLocallyClosed A := by
    have hA : A = (θ ∘ φ) '' S := by
      ext y
      simp only [A, S, φ, Set.mem_image, Function.comp_apply, θ,
        Homeomorph.piCongrLeft_symm_apply]
    rw [hA]
    obtain ⟨V, hV, hpre⟩ := by
      rw [hψ.isInducing.eq_induced, isOpen_induced_iff] at hSopen
      exact hSopen
    refine ⟨V, Set.range (θ ∘ φ), hV, hψ.isClosed_range, ?_⟩
    rw [← hpre, Set.image_preimage_eq_inter_range]
  refine ⟨hloc, ?_⟩
  -- Part 2: Construct the standard n-dimensional affine chart `Spec ℂ[Fin n] ⟶ ℙ^n_ℂ`
  let AwayRing := HomogeneousLocalization.Away (ComplexProjectiveSpace.UniversalGrading n) r
  let eAway : MvPolynomial (Fin n) (ULift ℤ) ≃+* AwayRing :=
    MvPolynomial.awayXEquiv (ULift ℤ) i
  let ψRing : AwayRing →+* MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.map ((algebraMap ℤ ℂ).comp ULift.ringEquiv.toRingHom)).comp eAway.symm.toRingHom
  let chartFst : Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ))
  let chartSndSpec : Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)) ⟶
      Spec (CommRingCat.of AwayRing) :=
    Spec.map (CommRingCat.ofHom ψRing)
  let awayι := Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) r
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  let chartN : Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)) ⟶
      ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
    Limits.pullback.lift chartFst (chartSndSpec ≫ awayι) (Subsingleton.elim _ _)
  have hChartFst : chartN ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
      chartFst :=
    Limits.pullback.lift_fst _ _ _
  have hChartSnd : chartN ≫ sndProj = chartSndSpec ≫ awayι :=
    Limits.pullback.lift_snd _ _ _
  have hChartPullback : IsPullback chartN chartSndSpec sndProj awayι := by
    let liftFun (s : Limits.PullbackCone sndProj awayι) :
        s.pt ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)) :=
      let fRing : ℂ →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℂ))).symm
          (s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))).unop).hom
      let gRing : AwayRing →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of AwayRing))).symm
          s.snd).unop).hom
      let hRing : MvPolynomial (Fin n) ℂ →+* Γ(s.pt, ⊤) :=
        MvPolynomial.eval₂Hom fRing (fun k => gRing (eAway (MvPolynomial.X k)))
      (ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of (MvPolynomial (Fin n) ℂ))))
        (Opposite.op (CommRingCat.ofHom hRing))
    have hlift_fst (s : Limits.PullbackCone sndProj awayι) :
        liftFun s ≫ chartFst =
          s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) := by
      apply (ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℂ))).symm.injective
      change (ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℂ))).symm
        (liftFun s ≫ Scheme.Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)).op) = _
      rw [ΓSpec.adjunction.homEquiv_naturality_right_symm]
      dsimp only [liftFun]
      rw [Equiv.symm_apply_apply]
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      ext c
      exact MvPolynomial.eval₂Hom_C _ _ c
    have hlift_snd (s : Limits.PullbackCone sndProj awayι) :
        liftFun s ≫ chartSndSpec = s.snd := by
      apply (ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of AwayRing))).symm.injective
      change (ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of AwayRing))).symm
        (liftFun s ≫ Scheme.Spec.map (CommRingCat.ofHom ψRing).op) = _
      rw [ΓSpec.adjunction.homEquiv_naturality_right_symm]
      dsimp only [liftFun]
      rw [Equiv.symm_apply_apply]
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      let fRing : ℂ →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℂ))).symm
          (s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))).unop).hom
      let gRing : AwayRing →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of AwayRing))).symm
          s.snd).unop).hom
      let hRing : MvPolynomial (Fin n) ℂ →+* Γ(s.pt, ⊤) :=
        MvPolynomial.eval₂Hom fRing (fun k => gRing (eAway (MvPolynomial.X k)))
      change hRing.comp ψRing = gRing
      suffices hcomp : (hRing.comp ψRing).comp eAway.toRingHom = gRing.comp eAway.toRingHom by
        ext z
        obtain ⟨p, rfl⟩ := eAway.surjective z
        exact DFunLike.congr_fun hcomp p
      apply MvPolynomial.ringHom_ext
      · intro c
        let φ1 : ℤ →+* Γ(s.pt, ⊤) :=
          ((hRing.comp ψRing).comp eAway.toRingHom).comp
            ((MvPolynomial.C : ULift ℤ →+* MvPolynomial (Fin n) (ULift ℤ)).comp
              (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
        let φ2 : ℤ →+* Γ(s.pt, ⊤) :=
          (gRing.comp eAway.toRingHom).comp
            ((MvPolynomial.C : ULift ℤ →+* MvPolynomial (Fin n) (ULift ℤ)).comp
              (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
        have huniq : φ1 (ULift.ringEquiv c) = φ2 (ULift.ringEquiv c) :=
          DFunLike.congr_fun (Subsingleton.elim φ1 φ2) (ULift.ringEquiv c)
        have huc : (ULift.ringEquiv (R := ℤ)).symm.toRingHom (ULift.ringEquiv c) = c :=
          ULift.ringEquiv.symm_apply_apply c
        simpa only [φ1, φ2, RingHom.coe_comp, Function.comp_apply, huc] using huniq
      · intro k
        simp [hRing, ψRing]
    refine ⟨⟨hChartSnd⟩, ⟨Limits.PullbackCone.IsLimit.mk hChartSnd liftFun ?_ hlift_snd ?_⟩⟩
    · intro s
      apply Limits.pullback.hom_ext
      · change (liftFun s ≫ chartN) ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
          s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))
        rw [Category.assoc, hChartFst]
        exact hlift_fst s
      · change (liftFun s ≫ chartN) ≫ sndProj = s.fst ≫ sndProj
        rw [Category.assoc, hChartSnd, ← Category.assoc, hlift_snd s, s.condition]
    · intro s m hmf hms
      apply (ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of (MvPolynomial (Fin n) ℂ)))).symm.injective
      dsimp only [liftFun]
      rw [Equiv.symm_apply_apply]
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      let fRing : ℂ →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℂ))).symm
          (s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))).unop).hom
      let gRing : AwayRing →+* Γ(s.pt, ⊤) :=
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of AwayRing))).symm
          s.snd).unop).hom
      let hRing : MvPolynomial (Fin n) ℂ →+* Γ(s.pt, ⊤) :=
        MvPolynomial.eval₂Hom fRing (fun k => gRing (eAway (MvPolynomial.X k)))
      change ((ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of (MvPolynomial (Fin n) ℂ)))).symm m).unop.hom = hRing
      apply MvPolynomial.ringHom_ext
      · intro c
        have hf : m ≫ Scheme.Spec.map
            (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)).op =
            s.fst ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) := by
          change m ≫ chartFst = _
          rw [← hChartFst, ← Category.assoc, hmf]
        have hf' := congrArg
          (fun t => ((ΓSpec.adjunction.homEquiv s.pt
            (Opposite.op (CommRingCat.of ℂ))).symm t).unop.hom c) hf
        rw [ΓSpec.adjunction.homEquiv_naturality_right_symm] at hf'
        exact hf'.trans (MvPolynomial.eval₂Hom_C fRing (fun k => gRing (eAway (MvPolynomial.X k))) c).symm
      · intro k
        have hms' : m ≫ Scheme.Spec.map (CommRingCat.ofHom ψRing).op = s.snd := hms
        have hs' := congrArg
          (fun t => ((ΓSpec.adjunction.homEquiv s.pt
            (Opposite.op (CommRingCat.of AwayRing))).symm t).unop.hom
            (eAway (MvPolynomial.X k))) hms'
        rw [ΓSpec.adjunction.homEquiv_naturality_right_symm] at hs'
        have hψk : ψRing (eAway (MvPolynomial.X k)) = MvPolynomial.X k := by
          simp [ψRing]
        change ((ΓSpec.adjunction.homEquiv s.pt
            (Opposite.op (CommRingCat.of (MvPolynomial (Fin n) ℂ)))).symm m).unop.hom
            (ψRing (eAway (MvPolynomial.X k))) = gRing (eAway (MvPolynomial.X k)) at hs'
        rw [hψk] at hs'
        exact hs'.trans (MvPolynomial.eval₂Hom_X' fRing (fun k => gRing (eAway (MvPolynomial.X k))) k).symm
  have hChartOpen : IsOpenImmersion chartN := by
    have : IsOpenImmersion awayι :=
      Proj.instIsOpenImmersionAwayι (ComplexProjectiveSpace.UniversalGrading n) r
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
    exact MorphismProperty.of_isPullback hChartPullback.flip inferInstance
  -- Part 3: Pull back `j.left` along `chartN`, get `I` and Krull dimension bound
  let V : Scheme := Limits.pullback j.left chartN
  let pW : V ⟶ W.left := Limits.pullback.fst j.left chartN
  let pA : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)) := Limits.pullback.snd j.left chartN
  have : IsOpenImmersion pW := inferInstance
  have : IsClosedImmersion pA := inferInstance
  obtain ⟨I, eV, hpA⟩ := IsClosedImmersion.Spec_iff.mp ‹IsClosedImmersion pA›
  refine ⟨I, ?_, ?_⟩
  · -- Krull dimension bound: `ringKrullDim (ℂ[Fin n] ⧸ I) ≤ d`
    have hdim1 : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) =
        topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I))) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
        (R := MvPolynomial (Fin n) ℂ ⧸ I)).symm
    have hdim2 : topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I))) ≤
        topologicalKrullDim V :=
      eV.inv.isOpenEmbedding.isInducing.topologicalKrullDim_le
    have hdim3 : topologicalKrullDim V ≤ topologicalKrullDim W.left :=
      pW.isOpenEmbedding.isInducing.topologicalKrullDim_le
    rw [hdim1]
    exact (hdim2.trans hdim3).trans hd
  · -- Part 4: Homeomorphism `A ≃ₜ realCoords '' MvPolynomial.zeroLocus ℂ I`
    let ins : (Fin n → ℂ) → (Fin (n + 1) → ℂ) :=
      fun a => i.insertNth (α := fun _ => ℂ) (1 : ℂ) a
    have hInsertNe : ∀ a : Fin n → ℂ, ins a ≠ 0 := by
      intro a h0
      have h1 : ins a i = 0 := congrFun h0 i
      simp [ins] at h1
    let F : (Fin n → ℂ) →
        (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) → ℝ) :=
      fun a k => hermitianProjectiveEmbedding n
        (ComplexProjectiveSpace.vectorToComplexPoint (ins a) (hInsertNe a)) (e k)
    let pt : (Fin n → ℂ) →
        (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))) :=
      fun a => Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
    have hChartN_eval : ∀ a : Fin n → ℂ,
        pt a ≫ chartN =
          ComplexProjectiveSpace.vectorToProjectiveSpace (ins a) (hInsertNe a) := by
      intro a
      apply Limits.pullback.hom_ext
      · change (pt a ≫ chartN) ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
          ComplexProjectiveSpace.vectorToProjectiveSpace (ins a) (hInsertNe a) ≫
            ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))
        rw [Category.assoc, hChartFst, ComplexProjectiveSpace.vectorToProjectiveSpace_toBase]
        dsimp only [pt, chartFst]
        rw [← Spec.map_comp]
        have hid : CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) ≫
            CommRingCat.ofHom (MvPolynomial.eval a) = 𝟙 (CommRingCat.of ℂ) := by
          apply CommRingCat.hom_ext
          ext c
          simp
        rw [hid, Spec.map_id]
      · change (pt a ≫ chartN) ≫ sndProj =
          ComplexProjectiveSpace.vectorToProjectiveSpace (ins a) (hInsertNe a) ≫ sndProj
        rw [Category.assoc, hChartSnd,
          show ComplexProjectiveSpace.vectorToProjectiveSpace (ins a) (hInsertNe a) ≫ sndProj =
            ComplexProjectiveSpace.chartIntegralProj (ins a) (hInsertNe a) from
            ComplexProjectiveSpace.vectorToProjectiveSpace_toProj _ _,
          ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt _ _ i (by simp [ins])]
        unfold ComplexProjectiveSpace.chartIntegralProjAt
        rw [← Category.assoc]
        dsimp only [pt, chartSndSpec, awayι]
        rw [← Spec.map_comp]
        congr 1
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply ComplexProjectiveSpace.awayRingHom_ext i
        · intro c
          exact DFunLike.congr_fun (ComplexProjectiveSpace.degreeZero_ringHom_unique
            (((MvPolynomial.eval a).comp ψRing).comp
              (HomogeneousLocalization.fromZeroRingHom
                (ComplexProjectiveSpace.UniversalGrading n) (Submonoid.powers r)))
            ((ComplexProjectiveSpace.awayCoordinateEvaluation (ins a) i (by simp [ins])).comp
              (HomogeneousLocalization.fromZeroRingHom
                (ComplexProjectiveSpace.UniversalGrading n) (Submonoid.powers r)))) c
        · intro k
          change MvPolynomial.eval a (ψRing (ComplexProjectiveSpace.chartCoordinate i k)) =
            ComplexProjectiveSpace.awayCoordinateEvaluation (ins a) i (by simp [ins])
              (ComplexProjectiveSpace.chartCoordinate i k)
          have hRhs : ComplexProjectiveSpace.awayCoordinateEvaluation (ins a) i (by simp [ins])
              (ComplexProjectiveSpace.chartCoordinate i k) = ins a k := by
            unfold ComplexProjectiveSpace.chartCoordinate
            rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk
              (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) k)]
            simp [ins]
          rw [hRhs]
          obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
          · simp [ins, ComplexProjectiveSpace.chartCoordinate_self]
          · have hcc : ComplexProjectiveSpace.chartCoordinate i (i.succAbove m) =
                eAway (MvPolynomial.X m) := by
              rw [show eAway (MvPolynomial.X m) = MvPolynomial.awayXDiv (ULift ℤ) i (i.succAbove m)
                from MvPolynomial.toAwayX_X (R := ULift ℤ) i m]
              rw [HomogeneousLocalization.ext_iff_val]
              rfl
            rw [hcc]
            simp [ins, ψRing]
    have hMem_zeroLocus : ∀ a : Fin n → ℂ,
        a ∈ MvPolynomial.zeroLocus ℂ I ↔
          ∃ x : Point ℂ W,
            Point.map j x =
              ComplexProjectiveSpace.vectorToComplexPoint (ins a) (hInsertNe a) := by
      intro a
      constructor
      · intro ha
        have hker : ∀ p ∈ I, MvPolynomial.eval a p = 0 := fun p hp => by
          simpa using (MvPolynomial.mem_zeroLocus_iff.mp ha) p hp
        let φq : (MvPolynomial (Fin n) ℂ ⧸ I) →+* ℂ :=
          Ideal.Quotient.lift I (MvPolynomial.eval a) hker
        let z : Spec (CommRingCat.of ℂ) ⟶ V := Spec.map (CommRingCat.ofHom φq) ≫ eV.inv
        have hzA : z ≫ pA = pt a := by
          rw [hpA]
          dsimp only [z, pt]
          rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
          apply congrArg Spec.map
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro p
          simp [φq]
        have hxJ : (z ≫ pW) ≫ j.left =
            ComplexProjectiveSpace.vectorToProjectiveSpace (ins a) (hInsertNe a) := by
          rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hzA, hChartN_eval]
        have hxW : (z ≫ pW) ≫ W.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
          rw [← Over.w j, ← Category.assoc, hxJ]
          exact ComplexProjectiveSpace.vectorToProjectiveSpace_toBase (ins a) (hInsertNe a)
        refine ⟨Over.homMk (z ≫ pW) hxW, ?_⟩
        apply Over.OverMorphism.ext
        exact hxJ
      · rintro ⟨x, hx⟩
        have hxJ : x.left ≫ j.left = pt a ≫ chartN := by
          rw [hChartN_eval]
          exact congrArg CommaMorphism.left hx
        let z : Spec (CommRingCat.of ℂ) ⟶ V := Limits.pullback.lift x.left (pt a) hxJ
        have hzA : (z ≫ eV.hom) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = pt a := by
          rw [Category.assoc, ← hpA]
          exact Limits.pullback.lift_snd _ _ _
        have hring : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage (z ≫ eV.hom) =
            CommRingCat.ofHom (MvPolynomial.eval a) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact hzA
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro p hp
        have hpeq := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hring) p
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at hpeq
        change MvPolynomial.eval a p = 0
        rw [← hpeq]
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    have hA_eq : A = F '' MvPolynomial.zeroLocus ℂ I := by
      ext y
      constructor
      · rintro ⟨x, hxS, rfl⟩
        have hxU : Point.map j x ∈ Point.overOpen U := by
          simpa [hrange] using hxS
        obtain ⟨v, hv⟩ := ComplexProjectiveSpace.surjective_vectorToComplexPoint (Point.map j x)
        have hi : v.1 i ≠ 0 := by
          have hpU : ComplexProjectiveSpace.vectorToComplexPoint v.1 v.2 ∈ Point.overOpen U := by
            simpa [hv] using hxU
          change ((ComplexProjectiveSpace.vectorToProjectiveSpace v.1 v.2) ≫ sndProj)
              (IsLocalRing.closedPoint ℂ) ∈
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r at hpU
          rw [show ComplexProjectiveSpace.vectorToProjectiveSpace v.1 v.2 ≫ sndProj =
              ComplexProjectiveSpace.chartIntegralProj v.1 v.2 from
            ComplexProjectiveSpace.vectorToProjectiveSpace_toProj v.1 v.2] at hpU
          change IsLocalRing.closedPoint ℂ ∈
            ComplexProjectiveSpace.chartIntegralProj v.1 v.2 ⁻¹ᵁ
              Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading n) r at hpU
          rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen v.1 v.2 r
            zero_lt_one (MvPolynomial.isHomogeneous_X _ _)] at hpU
          rw [show ComplexProjectiveSpace.coordinateEvaluationHom v.1 r = v.1 i by
            simp [r]] at hpU
          by_contra h0
          simp [h0] at hpU
          exact hpU
        let a : Fin n → ℂ := fun k => (v.1 i)⁻¹ * v.1 (i.succAbove k)
        have hvec : ins a = (v.1 i)⁻¹ • v.1 := by
          funext m
          obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i m
          · simp [ins, inv_mul_cancel₀ hi]
          · simp [ins, a]
        have hpt : ComplexProjectiveSpace.vectorToComplexPoint (ins a) (hInsertNe a) =
            Point.map j x := by
          rw [← hv]
          have hsm := ComplexProjectiveSpace.vectorToComplexPoint_smul v.1 v.2 (v.1 i)⁻¹
            (inv_ne_zero hi)
          simp_rw [hvec]
          exact hsm
        have ha : a ∈ MvPolynomial.zeroLocus ℂ I :=
          (hMem_zeroLocus a).mpr ⟨x, hpt.symm⟩
        refine ⟨a, ha, ?_⟩
        funext k
        simp only [F, hpt]
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨x, hx⟩ := (hMem_zeroLocus a).mp ha
        have hxS : Point.map j x ∈
            Set.range (ComplexProjectiveSpace.chartAffineComplexPointMap i) := by
          refine ⟨ComplexProjectiveSpace.vectorChartToAffinePoint i
            ⟨ins a, by simp [ins]⟩, ?_⟩
          rw [ComplexProjectiveSpace.chartVectorToComplexPoint_eq, ← hx]
        refine ⟨x, hxS, ?_⟩
        funext k
        simp only [F, hx]
    have hHerm_vec : ∀ (v : ComplexProjectiveSpace.CoordinateSpace n) (hv : v ≠ 0)
        (q : Fin (n + 1) × Fin (n + 1) × Bool),
        hermitianProjectiveEmbedding n (ComplexProjectiveSpace.vectorToComplexPoint v hv) q =
          (if q.2.2 then
            (v q.1 * star (v q.2.1) /
              (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).im
          else
            (v q.1 * star (v q.2.1) /
              (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).re) := by
      intro v hv q
      unfold hermitianProjectiveEmbedding
      set w' := Function.surjInv
        (ComplexProjectiveSpace.surjective_vectorToComplexPoint (n := n))
        (ComplexProjectiveSpace.vectorToComplexPoint v hv)
      have hw' : ComplexProjectiveSpace.vectorToComplexPoint w'.1 w'.2 =
          ComplexProjectiveSpace.vectorToComplexPoint v hv :=
        Function.surjInv_eq
          (f := fun u : {u : ComplexProjectiveSpace.CoordinateSpace n // u ≠ 0} =>
            ComplexProjectiveSpace.vectorToComplexPoint u.1 u.2) _ _
      have hmk : Projectivization.mk ℂ w'.1 w'.2 = Projectivization.mk ℂ v hv :=
        projectivization_injective n (by
          rw [ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
            ComplexProjectiveSpace.projectivizationToComplexPoint_mk, hw'])
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w'.1 v w'.2 hv).mp hmk
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
        exact w'.2 hc.symm
      have hDc : (∑ k : Fin (n + 1), Complex.normSq ((c • v) k)) =
          Complex.normSq c * (∑ k : Fin (n + 1), Complex.normSq (v k)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
      have hNum : ((c • v) q.1) * star ((c • v) q.2.1) =
          ((Complex.normSq c : ℝ) : ℂ) * (v q.1 * star (v q.2.1)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul]
        calc (c * v q.1) * ((starRingEnd ℂ) c * (starRingEnd ℂ) (v q.2.1))
            = (c * (starRingEnd ℂ) c) * (v q.1 * (starRingEnd ℂ) (v q.2.1)) := by ring
          _ = ((Complex.normSq c : ℝ) : ℂ) * (v q.1 * (starRingEnd ℂ) (v q.2.1)) := by
            rw [Complex.mul_conj c]
      have hr : ((Complex.normSq c : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Complex.normSq_pos.mpr hc0)
      have hcomplex : ((c • v) q.1 * star ((c • v) q.2.1) /
            (((∑ k : Fin (n + 1), Complex.normSq ((c • v) k) : ℝ) : ℂ))) =
          (v q.1 * star (v q.2.1) /
            (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))) := by
        rw [hNum, hDc, Complex.ofReal_mul]
        exact mul_div_mul_left _ _ hr
      rw [hc] at hcomplex
      split_ifs <;> rw [hcomplex]
    have hDpos : ∀ a : Fin n → ℂ,
        0 < ∑ r : Fin (n + 1), Complex.normSq (ins a r) := by
      intro a
      apply Finset.sum_pos'
      · intro r _
        exact Complex.normSq_nonneg _
      · exact ⟨i, Finset.mem_univ i, by simp [ins]⟩
    have hF_cont : Continuous F := by
      have hInsCoord : ∀ m : Fin (n + 1), Continuous (fun a : Fin n → ℂ => ins a m) := by
        intro m
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i m
        · simpa [ins] using continuous_const
        · simpa [ins] using continuous_apply k
      have hDenCont : Continuous (fun a : Fin n → ℂ =>
          ((∑ r : Fin (n + 1), Complex.normSq (ins a r) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun r _ => Complex.continuous_normSq.comp (hInsCoord r))
      apply continuous_pi
      intro idx
      have hEqIdx : (fun a : Fin n → ℂ => F a idx) = fun a =>
          if (e idx).2.2 then
            (ins a (e idx).1 * star (ins a (e idx).2.1) /
              (((∑ r : Fin (n + 1), Complex.normSq (ins a r) : ℝ) : ℂ))).im
          else
            (ins a (e idx).1 * star (ins a (e idx).2.1) /
              (((∑ r : Fin (n + 1), Complex.normSq (ins a r) : ℝ) : ℂ))).re :=
        funext fun a => hHerm_vec (ins a) (hInsertNe a) (e idx)
      rw [hEqIdx]
      have hQuot : Continuous (fun a : Fin n → ℂ =>
          ins a (e idx).1 * star (ins a (e idx).2.1) /
            (((∑ r : Fin (n + 1), Complex.normSq (ins a r) : ℝ) : ℂ))) :=
        ((hInsCoord _).mul (continuous_star.comp (hInsCoord _))).div hDenCont
          (fun a => Complex.ofReal_ne_zero.mpr (ne_of_gt (hDpos a)))
      cases hb : (e idx).2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Complex.continuous_re.comp hQuot
      · simp only [↓reduceIte]
        exact Complex.continuous_im.comp hQuot
    let G : (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) → ℝ) → (Fin n → ℂ) :=
      fun y k =>
        ((y (e.symm (i.succAbove k, i, false)) / y (e.symm (i, i, false)) : ℝ) : ℂ) +
          ((y (e.symm (i.succAbove k, i, true)) / y (e.symm (i, i, false)) : ℝ) : ℂ) * Complex.I
    have hFa_diag : ∀ a : Fin n → ℂ,
        F a (e.symm (i, i, false)) =
          (∑ r : Fin (n + 1), Complex.normSq (ins a r))⁻¹ := by
      intro a
      dsimp only [F]
      rw [Equiv.apply_symm_apply, hHerm_vec]
      set D : ℝ := ∑ r : Fin (n + 1), Complex.normSq (ins a r)
      have hi1 : ins a i = 1 := by simp [ins]
      simp only [Bool.false_eq_true, ↓reduceIte, hi1, star_one, mul_one, one_div,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    have hGF : ∀ a : Fin n → ℂ, G (F a) = a := by
      intro a
      set D : ℝ := ∑ r : Fin (n + 1), Complex.normSq (ins a r) with hDdef
      have hDne : D ≠ 0 := ne_of_gt (hDpos a)
      have hi1 : ins a i = 1 := by simp [ins]
      funext k
      have hk1 : ins a (i.succAbove k) = a k := by simp [ins]
      have hre : F a (e.symm (i.succAbove k, i, false)) / F a (e.symm (i, i, false)) = (a k).re := by
        rw [hFa_diag a]
        dsimp only [F]
        rw [Equiv.apply_symm_apply, hHerm_vec, ← hDdef]
        simp only [Bool.false_eq_true, ↓reduceIte, hi1, hk1, star_one, mul_one,
          Complex.div_ofReal_re, div_inv_eq_mul, div_mul_cancel₀ _ hDne]
      have him : F a (e.symm (i.succAbove k, i, true)) / F a (e.symm (i, i, false)) = (a k).im := by
        rw [hFa_diag a]
        dsimp only [F]
        rw [Equiv.apply_symm_apply, hHerm_vec, ← hDdef]
        simp only [↓reduceIte, hi1, hk1, star_one, mul_one,
          Complex.div_ofReal_im, div_inv_eq_mul, div_mul_cancel₀ _ hDne]
      dsimp only [G]
      rw [hre, him, Complex.re_add_im]
    have hG_contOn : ContinuousOn G A := by
      have hne : ∀ y ∈ A, y (e.symm (i, i, false)) ≠ 0 := by
        intro y hy
        rw [hA_eq] at hy
        obtain ⟨a, _, rfl⟩ := hy
        rw [hFa_diag a]
        exact inv_ne_zero (ne_of_gt (hDpos a))
      rw [continuousOn_pi]
      intro k
      have hre : ContinuousOn
          (fun y => y (e.symm (i.succAbove k, i, false)) / y (e.symm (i, i, false))) A :=
        (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn hne
      have him : ContinuousOn
          (fun y => y (e.symm (i.succAbove k, i, true)) / y (e.symm (i, i, false))) A :=
        (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn hne
      exact (Complex.continuous_ofReal.comp_continuousOn hre).add
        ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)
    have hF_homeo : Nonempty (MvPolynomial.zeroLocus ℂ I ≃ₜ A) := by
      refine ⟨{
        toFun := fun x => ⟨F x.1, by rw [hA_eq]; exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨G y.1, by
          have hy : y.1 ∈ F '' MvPolynomial.zeroLocus ℂ I := by rw [← hA_eq]; exact y.2
          obtain ⟨a, ha, hFa⟩ := hy
          rw [← hFa, hGF a]
          exact ha⟩
        left_inv := fun x => Subtype.ext (hGF x.1)
        right_inv := fun y => by
          apply Subtype.ext
          have hy : y.1 ∈ F '' MvPolynomial.zeroLocus ℂ I := by rw [← hA_eq]; exact y.2
          obtain ⟨a, _, hFa⟩ := hy
          change F (G y.1) = y.1
          rw [← hFa, hGF a]
        continuous_toFun := Continuous.subtype_mk (hF_cont.comp continuous_subtypeVal)
          (fun x => by rw [hA_eq]; exact ⟨x.1, x.2, rfl⟩)
        continuous_invFun := Continuous.subtype_mk
          (hG_contOn.comp_continuous continuous_subtypeVal (fun y => y.2))
          (fun y => by
            have hy : y.1 ∈ F '' MvPolynomial.zeroLocus ℂ I := by rw [← hA_eq]; exact y.2
            obtain ⟨a, ha, hFa⟩ := hy
            change G y.1 ∈ MvPolynomial.zeroLocus ℂ I
            rw [← hFa, hGF a]
            exact ha)
      }⟩
    let Rmap : (Fin n → ℂ) ≃ₜ (Fin (n + n) → ℝ) := {
      toFun := fun x => Fin.append (fun k => (x k).re) (fun k => (x k).im)
      invFun := fun y k =>
        ((y (Fin.castAdd n k) : ℝ) : ℂ) + ((y (Fin.natAdd n k) : ℝ) : ℂ) * Complex.I
      left_inv := fun x => by
        funext k
        dsimp only
        rw [Fin.append_left, Fin.append_right, Complex.re_add_im]
      right_inv := fun y => by
        funext m
        refine Fin.addCases (fun k => ?_) (fun k => ?_) m
        · dsimp only
          rw [Fin.append_left]
          simp
        · dsimp only
          rw [Fin.append_right]
          simp
      continuous_toFun := by
        apply continuous_pi
        intro m
        refine Fin.addCases (fun k => ?_) (fun k => ?_) m
        · have hfun : (fun x : Fin n → ℂ =>
              Fin.append (fun j => (x j).re) (fun j => (x j).im) (Fin.castAdd n k)) =
              fun x => (x k).re := funext fun x => Fin.append_left _ _ k
          rw [hfun]
          exact Complex.continuous_re.comp (continuous_apply k)
        · have hfun : (fun x : Fin n → ℂ =>
              Fin.append (fun j => (x j).re) (fun j => (x j).im) (Fin.natAdd n k)) =
              fun x => (x k).im := funext fun x => Fin.append_right _ _ k
          rw [hfun]
          exact Complex.continuous_im.comp (continuous_apply k)
      continuous_invFun := by
        apply continuous_pi
        intro k
        exact (Complex.continuous_ofReal.comp (continuous_apply (Fin.castAdd n k))).add
          ((Complex.continuous_ofReal.comp (continuous_apply (Fin.natAdd n k))).mul continuous_const)
    }
    have hR_homeo : Nonempty (MvPolynomial.zeroLocus ℂ I ≃ₜ
        ((fun x : Fin n → ℂ =>
          Fin.append (fun k => (x k).re) (fun k => (x k).im)) '' MvPolynomial.zeroLocus ℂ I)) :=
      ⟨Rmap.image (MvPolynomial.zeroLocus ℂ I)⟩
    obtain ⟨h1⟩ := hF_homeo
    obtain ⟨h2⟩ := hR_homeo
    exact ⟨h1.symm.trans h2⟩

end HodgeAtoms

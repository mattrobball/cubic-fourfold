module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonzero complex vector spans the unit ideal in `ℂ`. -/
theorem masterTwoWeight_span_eq_top {d : ℕ} {v : CoordinateSpace d} (hv : v ≠ 0) :
    Ideal.span (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by simpa using not_exists.mp h i)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    (isUnit_iff_ne_zero.mpr hi)

/-- Evaluation of the integral coordinate ring at a complex vector is evaluation
of variables. -/
theorem masterTwoWeight_coordinateEvaluationHom {d : ℕ} (v : CoordinateSpace d) :
    coordinateEvaluationHom v =
      eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [coordinateEvaluationHom, coordinateGlobalSectionsHom]
  · intro j
    simp [coordinateEvaluationHom]

/-- On a standard chart, the away coordinate evaluation at `v` is the homogeneous
localization lift of evaluation at `v`. -/
theorem masterTwoWeight_awayCoordinateEvaluation {d : ℕ} (v : CoordinateSpace d)
    (s : Fin (d + 1)) (hs : v s ≠ 0) :
    awayCoordinateEvaluation v s hs =
      HomogeneousLocalization.Away.lift (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))
        (eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v)
        (isUnit_iff_ne_zero.mpr (by simpa using hs)) := by
  ext z
  obtain ⟨n, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))
    (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) s) z
  have hr' : r ∈ homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ) n := by
    simpa using hr
  rw [awayCoordinateEvaluation_mk v s hs n r hr',
    masterTwoWeight_coordinateEvaluationHom]
  have hlift := HomogeneousLocalization.Away.lift_mk
    (𝒜 := homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))
    (eval₂Hom ((Int.castRingHom ℂ).comp
      (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v)
    (isUnit_iff_ne_zero.mpr (by simpa using hs))
    (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) s) n r hr
  rw [hlift]
  simp [IsUnit.unit_spec]

/-- The chart point at `v` in the integral projective spectrum is the morphism
from global sections given by evaluation at `v`. -/
theorem masterTwoWeight_chartIntegralProjAt_eq {d : ℕ} (v : CoordinateSpace d)
    (s : Fin (d + 1)) (hs : v s ≠ 0) :
    ∃ hf : (HomogeneousIdeal.irrelevant
        (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))).toIdeal.map
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
        (eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v)) = ⊤,
      chartIntegralProjAt v s hs =
        Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
            (eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v)) hf := by
  have hfmap : (HomogeneousIdeal.irrelevant
        (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ))).toIdeal.map
      (eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom) v) = ⊤ := by
    rw [MvPolynomial.irrelevant_eq_span_X, Ideal.map_span, ← Set.range_comp]
    have hcomp : (eval₂Hom ((Int.castRingHom ℂ).comp (ULift.ringEquiv.{0, 0} : ULift.{0, 0} ℤ ≃+* ℤ).toRingHom)
        v) ∘ (MvPolynomial.X : Fin (d + 1) →
          MvPolynomial (Fin (d + 1)) (ULift.{0, 0} ℤ)) = v :=
      funext fun i => by simp
    rw [hcomp]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩)
      (isUnit_iff_ne_zero.mpr hs)
  refine ⟨by rw [← Ideal.map_map, hfmap, Ideal.map_top], ?_⟩
  show Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v s hs)) ≫
      Proj.awayι (UniversalGrading d) (MvPolynomial.X s)
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one = _
  rw [masterTwoWeight_awayCoordinateEvaluation v s hs]
  exact (Proj.fromOfGlobalSections_Spec_eq_awayLift _ hfmap one_pos
    (MvPolynomial.X_mem_homogeneousSubmodule s)
    (isUnit_iff_ne_zero.mpr (by simpa using hs))).symm

/-- The complex point of projective space defined by a nonzero vector `v` is the
projective coordinate point of `v`. -/
theorem masterTwoWeight_vectorToComplexPoint_eq {d : ℕ} (v : CoordinateSpace d)
    (hv : v ≠ 0) :
    (vectorToComplexPoint v hv).left =
      projectiveCoordinatePoint (R := ℂ) v (masterTwoWeight_span_eq_top hv) := by
  obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by simpa using not_exists.mp h i)
  apply Limits.pullback.hom_ext
  · change vectorToProjectiveSpace v hv ≫
        ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ) =
      projectiveCoordinatePoint v (masterTwoWeight_span_eq_top hv) ≫
        ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ)
    rw [vectorToProjectiveSpace_toBase, projectiveCoordinatePoint_toBase]
    simp
  · change vectorToProjectiveSpace v hv ≫
        Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
          (Limits.terminal.from (Proj (UniversalGrading d))) =
      projectiveCoordinatePoint v (masterTwoWeight_span_eq_top hv) ≫
        Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
          (Limits.terminal.from (Proj (UniversalGrading d)))
    have hsnd : vectorToProjectiveSpace v hv ≫
        Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
          (Limits.terminal.from (Proj (UniversalGrading d))) =
        chartIntegralProj v hv :=
      Limits.pullback.lift_snd _ _ _
    rw [hsnd, chartIntegralProj_eq_chartIntegralProjAt v hv s hs]
    obtain ⟨hf, hpcp⟩ := projectiveCoordinatePoint_snd (R := ℂ) v
      (masterTwoWeight_span_eq_top hv)
    obtain ⟨hf', hchart⟩ := masterTwoWeight_chartIntegralProjAt_eq v s hs
    rw [hpcp, hchart]

/-- A bijective matrix `M` induces a morphism of projective space `P^d` over `Spec ℂ`
acting on homogeneous coordinates by `M`. -/
theorem masterTwoWeight_projLin_exists {d : ℕ} (M : Fin (d + 1) → Fin (d + 1) → ℂ)
    (hM : Function.Bijective (fun v : Fin (d + 1) → ℂ => fun i => ∑ j, M i j * v j)) :
    ∃ (lin : Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S) ⟶
        Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S))
      (hMne : ∀ v : CoordinateSpace d, v ≠ 0 → (fun i => ∑ j, M i j * v j) ≠ 0),
      ∀ (v : CoordinateSpace d) (hv : v ≠ 0),
        Point.map lin (vectorToComplexPoint v hv) =
          vectorToComplexPoint (fun i => ∑ j, M i j * v j) (hMne v hv) := by
  classical
  set 𝒜 := homogeneousSubmodule (Fin (d + 1)) ℂ with h𝒜
  set L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ) := Matrix.toLin' (Matrix.of M) with hL
  have hLapply : ∀ v i, L v i = ∑ j, M i j * v j := by
    intro v i
    simp [hL, Matrix.mulVec, dotProduct]
  have hMne : ∀ v : CoordinateSpace d, v ≠ 0 → (fun i => ∑ j, M i j * v j) ≠ 0 := by
    intro v hv h
    apply hv
    have hinj : Function.Injective L := by
      intro a b hab
      apply hM.1
      funext i
      show (∑ j, M i j * a j) = ∑ j, M i j * b j
      rw [← hLapply a i, ← hLapply b i, hab]
    have hLv : L v = 0 := funext fun i => by rw [hLapply]; exact congrFun h i
    have : L v = L 0 := by rw [hLv, map_zero]
    exact hinj this
  have hLbij : Function.Bijective L := by
    constructor
    · intro a b hab
      have h1 : (fun i => ∑ j, M i j * a j) = (fun i => ∑ j, M i j * b j) :=
        funext fun i => by rw [← hLapply, ← hLapply, hab]
      exact hM.1 h1
    · intro w
      obtain ⟨v, hv⟩ := hM.2 w
      exact ⟨v, funext fun i => by rw [hLapply]; exact congrFun hv i⟩
  set e := LinearEquiv.ofBijective L hLbij with he
  have heapply : ∀ w, e w = L w := fun w => LinearEquiv.ofBijective_apply L w
  set N : Fin (d + 1) → Fin (d + 1) → ℂ := fun i j => e.symm (Pi.single j (1 : ℂ)) i with hN
  have hNapply : ∀ (w : Fin (d + 1) → ℂ) i, e.symm w i = ∑ k, N i k * w k := by
    intro w i
    have hw : w = ∑ k : Fin (d + 1), w k • Pi.single k (1 : ℂ) := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · simp
    have hsum : e.symm w = ∑ k : Fin (d + 1), w k • e.symm (Pi.single k (1 : ℂ)) := by
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul]
    rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hMN : ∀ i j, ∑ k, M i k * N k j = if j = i then (1 : ℂ) else 0 := by
    intro i j
    have h1 : L (e.symm (Pi.single j (1 : ℂ))) i =
        (Pi.single j (1 : ℂ) : Fin (d + 1) → ℂ) i := by
      have h2 : e (e.symm (Pi.single j (1 : ℂ))) = Pi.single j (1 : ℂ) :=
        LinearEquiv.apply_symm_apply e _
      rw [heapply] at h2
      exact congrFun h2 i
    rw [hLapply] at h1
    rw [h1]
    simp only [Pi.single_apply]
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hNM : ∀ i j, ∑ k, N i k * M k j = if j = i then (1 : ℂ) else 0 := by
    intro i j
    have h1 : e.symm (L (Pi.single j (1 : ℂ))) = Pi.single j (1 : ℂ) := by
      rw [← heapply]
      exact LinearEquiv.symm_apply_apply e _
    have h2 := congrFun h1 i
    rw [hNapply] at h2
    have hMk : ∀ k, M k j = L (Pi.single j (1 : ℂ)) k := by
      intro k
      rw [hLapply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        rw [Pi.single_eq_of_ne hlj]
        simp
      · simp
    calc (∑ k, N i k * M k j) = ∑ k, N i k * L (Pi.single j (1 : ℂ)) k :=
          Finset.sum_congr rfl fun k _ => by rw [hMk k]
      _ = (Pi.single j (1 : ℂ) : Fin (d + 1) → ℂ) i := h2
      _ = if j = i then (1 : ℂ) else 0 := by
          simp only [Pi.single_apply]
          by_cases h : j = i
          · simp [h]
          · simp [h, Ne.symm h]
  set F0 : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
    aeval (fun j => ∑ i, C (M j i) * X i) with hF0
  set G0 : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
    aeval (fun j => ∑ i, C (N j i) * X i) with hG0
  have hlin1 : ∀ j : Fin (d + 1), (∑ i, C (M j i) * X i).IsHomogeneous 1 := by
    intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact isHomogeneous_C_mul_X _ _
  have hlin2 : ∀ j : Fin (d + 1), (∑ i, C (N j i) * X i).IsHomogeneous 1 := by
    intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact isHomogeneous_C_mul_X _ _
  have hFG : ∀ j : Fin (d + 1), F0 (G0 (X j)) = X j := by
    intro j
    have step1 : F0 (G0 (X j)) = ∑ k, C (∑ i, N j i * M i k) * X k := by
      simp only [hF0, hG0, aeval_X, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
    rw [step1]
    have hcoeff : ∀ k : Fin (d + 1), (∑ i, N j i * M i k) = if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [hNM j k]
    rw [Finset.sum_eq_single j]
    · simp [hcoeff j]
    · intro k _ hkj
      simp [hcoeff k, hkj]
    · simp
  have hGF : ∀ j : Fin (d + 1), G0 (F0 (X j)) = X j := by
    intro j
    have step1 : G0 (F0 (X j)) = ∑ k, C (∑ i, M j i * N i k) * X k := by
      simp only [hF0, hG0, aeval_X, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
    rw [step1]
    have hcoeff : ∀ k : Fin (d + 1), (∑ i, M j i * N i k) = if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [hMN j k]
    rw [Finset.sum_eq_single j]
    · simp [hcoeff j]
    · intro k _ hkj
      simp [hcoeff k, hkj]
    · simp
  set F : 𝒜 →+*ᵍ 𝒜 := ⟨F0.toRingHom, fun {i} {x} hx => by
    have hx1 : x.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i x).mp hx
    have := hx1.aeval _ (fun j => hlin1 j)
    simpa [hF0, h𝒜, MvPolynomial.mem_homogeneousSubmodule] using this⟩ with hF
  have hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map F := by
    have hf' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map F).toIdeal := by
      rw [HomogeneousIdeal.toIdeal_map, MvPolynomial.irrelevant_eq_span_X,
        Ideal.map_span, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hmem : G0 (X j) ∈ Ideal.span (Set.range (X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ)) := by
        simp only [hG0, aeval_X]
        apply Ideal.sum_mem
        intro i _
        apply Ideal.mul_mem_left
        exact Ideal.subset_span ⟨i, rfl⟩
      have h2 := Ideal.mem_map_of_mem F0.toRingHom hmem
      rw [show F0.toRingHom (G0 (X j)) = X j from hFG j, Ideal.map_span] at h2
      exact h2
    exact hf'
  set linS : ProjectiveSpace (Fin (d + 1)) S ⟶ ProjectiveSpace (Fin (d + 1)) S :=
    (projectiveSpaceProjIso (Fin (d + 1)) ℂ).inv ≫ Proj.map F hf ≫ (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom with hlinS
  have hmapSpec : Proj.map F hf ≫ Proj.projToSpec (Fin (d + 1)) ℂ = Proj.projToSpec (Fin (d + 1)) ℂ := by
    have h1 : Proj.projToSpec (Fin (d + 1)) ℂ =
        Proj.toSpecCoeff (homogeneousSubmodule (Fin (d + 1)) ℂ) := by
      simp only [Proj.projToSpec, Proj.toSpecCoeff_def]
    rw [h1]
    exact Proj.map_toSpecCoeff 𝒜 F hf (fun r => by
      apply Subtype.ext
      simp [hF, hF0, GradedRingHom.gradedZeroRingHom])
  have hover : linS ≫ ProjectiveSpace.toBase (Fin (d + 1)) S = ProjectiveSpace.toBase (Fin (d + 1)) S := by
    calc linS ≫ ProjectiveSpace.toBase (Fin (d + 1)) S
        = (projectiveSpaceProjIso (Fin (d + 1)) ℂ).inv ≫ (Proj.map F hf ≫ Proj.projToSpec (Fin (d + 1)) ℂ) := by
          rw [hlinS, Category.assoc, Category.assoc, projectiveSpaceProjIso_hom_toBase]
      _ = (projectiveSpaceProjIso (Fin (d + 1)) ℂ).inv ≫ Proj.projToSpec (Fin (d + 1)) ℂ := by rw [hmapSpec]
      _ = (projectiveSpaceProjIso (Fin (d + 1)) ℂ).inv ≫ (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom ≫ ProjectiveSpace.toBase (Fin (d + 1)) S := by
          rw [projectiveSpaceProjIso_hom_toBase]
      _ = ProjectiveSpace.toBase (Fin (d + 1)) S := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨Over.homMk linS hover, hMne, fun v hv => ?_⟩
  apply Over.OverMorphism.ext
  show (vectorToComplexPoint v hv).left ≫ linS =
    (vectorToComplexPoint (fun i => ∑ j, M i j * v j) (hMne v hv)).left
  rw [masterTwoWeight_vectorToComplexPoint_eq]
  have hspanv : Ideal.span (Set.range v) = ⊤ := masterTwoWeight_span_eq_top hv
  have hspanMv : Ideal.span (Set.range (fun i => ∑ j, M i j * v j)) = ⊤ :=
    masterTwoWeight_span_eq_top (hMne v hv)
  have hcomp_eq : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
        (eval₂Hom (algebraMap ℂ ℂ) v)).comp F.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
        (eval₂Hom (algebraMap ℂ ℂ) (fun i => ∑ j, M i j * v j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [hF, hF0]
    · intro j
      simp [hF, hF0, map_sum]
  calc projectiveCoordinatePoint (R := ℂ) v hspanv ≫ linS
      = ((projectiveCoordinatePoint (R := ℂ) v hspanv ≫ (projectiveSpaceProjIso (Fin (d + 1)) ℂ).inv) ≫
          Proj.map F hf) ≫ (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom := by
        rw [hlinS, ← Category.assoc, ← Category.assoc]
    _ = (Proj.fromOfGlobalSections 𝒜
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
            (eval₂Hom (algebraMap ℂ ℂ) v))
          (irrelevant_ideal_map_eval₂Hom_eq_top v hspanv) ≫ Proj.map F hf) ≫
          (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom := by
        rw [projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv]
    _ = Proj.fromOfGlobalSections 𝒜
          (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
            (eval₂Hom (algebraMap ℂ ℂ) v)).comp F.toRingHom)
          (by rw [hcomp_eq]; exact irrelevant_ideal_map_eval₂Hom_eq_top _ hspanMv) ≫
          (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom := by
        congr 1
        exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map F hf _
          (irrelevant_ideal_map_eval₂Hom_eq_top v hspanv) _
    _ = Proj.fromOfGlobalSections 𝒜
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
            (eval₂Hom (algebraMap ℂ ℂ) (fun i => ∑ j, M i j * v j)))
          (irrelevant_ideal_map_eval₂Hom_eq_top _ hspanMv) ≫ (projectiveSpaceProjIso (Fin (d + 1)) ℂ).hom := by
        congr 1
        exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr hcomp_eq _ _
    _ = projectiveCoordinatePoint (R := ℂ) (fun i => ∑ j, M i j * v j) hspanMv := by
        rw [← projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv _ hspanMv,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (vectorToComplexPoint (fun i => ∑ j, M i j * v j) (hMne v hv)).left :=
        (masterTwoWeight_vectorToComplexPoint_eq _ _).symm

end HodgeAtoms

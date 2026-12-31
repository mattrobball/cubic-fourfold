module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

public section

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The complex points in the image of a closed subscheme of projective space are exactly the
points represented by nonzero homogeneous coordinate vectors on which a homogeneous ideal
vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image.child1.closed_image_homogeneous_ideal"]
theorem projectiveSubschemeClosedImageHomogeneousIdeal (n : Nat)
    (X : Over (Spec (CommRingCat.of ℂ)))
    (j : X ⟶ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))
    [IsClosedImmersion j.left] :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      ∀ (v : ComplexProjectiveSpace.CoordinateSpace n) (hv : v ≠ 0),
        (∀ f ∈ I, MvPolynomial.eval v f = 0) ↔
          ComplexProjectiveSpace.vectorToComplexPoint v hv ∈ Set.range (Point.map j) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let stdIso : Proj 𝒜 ≅ ProjectiveSpace.{0, 0} (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
    HodgeAtoms.standardProjectiveComparison n
  -- closed immersion into Proj over ℂ
  have hjP : IsClosedImmersion (j.left ≫ stdIso.inv) := by infer_instance
  let t : Set (ProjectiveSpectrum 𝒜) := Set.range (j.left ≫ stdIso.inv)
  have htClosed : IsClosed t :=
    (IsClosedImmersion.isClosedEmbedding (j.left ≫ stdIso.inv)).isClosed_range
  let Ih := ProjectiveSpectrum.vanishingIdeal (𝒜 := 𝒜) t
  let I := Ih.toIdeal
  have hIhom : I.IsHomogeneous 𝒜 := Ih.isHomogeneous
  refine ⟨I, hIhom, ?_⟩
  intro v hv
  have hstd_fst :
      stdIso.hom ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (n + 1)) ℂ :=
    IsPullback.isoPullback_hom_fst _
  have hstd_snd :
      stdIso.hom ≫
        Limits.pullback.snd
          (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
          (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) =
        @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) :=
    IsPullback.isoPullback_hom_snd _
  -- Proj point from v and its eval characterization
  have hpoint : ∃ qC : Spec (CommRingCat.of ℂ) ⟶ Proj 𝒜,
      qC ≫ stdIso.hom = ComplexProjectiveSpace.vectorToProjectiveSpace v hv ∧
      ∀ (p : Spec (CommRingCat.of ℂ)) (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
        f ∈ 𝒜 d →
        (f ∈ (show ProjectiveSpectrum 𝒜 from qC p).asHomogeneousIdeal ↔
          MvPolynomial.eval v f = 0) := by
    obtain ⟨k, hvk⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
    let R := ULift.{0, 0} ℤ
    let : Algebra R ℂ := ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
    let xk : MvPolynomial (Fin (n + 1)) ℂ := Proj.gradedMap R ℂ (MvPolynomial.X k)
    have hxk_eq : xk = MvPolynomial.X k := Proj.gradedMap_X R ℂ k
    have hxk : xk ∈ 𝒜 1 := by
      rw [hxk_eq]
      simpa [𝒜, MvPolynomial.mem_homogeneousSubmodule] using
        MvPolynomial.isHomogeneous_X ℂ k
    let ev : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ := MvPolynomial.eval v
    have hevk : ev xk = v k := by rw [hxk_eq]; simp [ev]
    let evAway : HomogeneousLocalization.Away 𝒜 xk →+* ℂ :=
      (IsLocalization.Away.lift (S := Localization.Away xk) xk
        (show IsUnit (ev xk) by rw [hevk]; exact isUnit_iff_ne_zero.mpr hvk)).comp
        (algebraMap (HomogeneousLocalization.Away 𝒜 xk) (Localization.Away xk))
    let qC : Spec (CommRingCat.of ℂ) ⟶ Proj 𝒜 :=
      Spec.map (CommRingCat.ofHom evAway) ≫ Proj.awayι 𝒜 xk hxk Nat.one_pos
    refine ⟨qC, ?_, ?_⟩
    · apply Limits.pullback.hom_ext
      · change (qC ≫ stdIso.hom) ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
            ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
              ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))
        rw [Category.assoc, hstd_fst, ComplexProjectiveSpace.vectorToProjectiveSpace_toBase]
        dsimp only [qC]
        rw [Category.assoc, Proj.awayι_projToSpec, ← Spec.map_comp]
        have hid : CommRingCat.ofHom (algebraMap ℂ (HomogeneousLocalization.Away 𝒜 xk)) ≫
            CommRingCat.ofHom evAway = 𝟙 (CommRingCat.of ℂ) := by
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro c
          change evAway (algebraMap ℂ (HomogeneousLocalization.Away 𝒜 xk) c) = c
          simp only [evAway, RingHom.coe_comp, Function.comp_apply,
            HomogeneousLocalization.algebraMap_apply]
          change (IsLocalization.Away.lift (S := Localization.Away xk) xk _)
            (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (Localization.Away xk)
              (MvPolynomial.C c)) = c
          rw [IsLocalization.Away.lift_eq]
          simp [ev]
        rw [hid, Spec.map_id]
      · calc
          (qC ≫ stdIso.hom) ≫
              Limits.pullback.snd
                (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) =
            qC ≫ (stdIso.hom ≫
              Limits.pullback.snd
                (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n)))) :=
            Category.assoc _ _ _
          _ = qC ≫ @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
                (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) := by
            rw [hstd_snd]
          _ = ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
                Limits.pullback.snd
                  (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                  (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) := by
            refine Eq.trans ?_ (Limits.pullback.lift_snd (𝟙 (Spec (CommRingCat.of ℂ)))
              (ComplexProjectiveSpace.chartIntegralProj v hv) _).symm
            rw [ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv k hvk]
            dsimp only [qC, ComplexProjectiveSpace.chartIntegralProjAt]
            have haway :
                Proj.awayι 𝒜 xk hxk Nat.one_pos ≫ Proj.projMap (Fin (n + 1)) R ℂ =
                  Spec.map (CommRingCat.ofHom
                    (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ) (MvPolynomial.X k))) ≫
                    Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k)
                      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one :=
              Proj.awayι_comp_map (Proj.gradedMap R ℂ)
                (Proj.irrelevant_le_map_gradedMap (Fin (n + 1)) R ℂ) zero_lt_one
                (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X R k)
            rw [Category.assoc, haway, ← Category.assoc, ← Spec.map_comp]
            congr 2
            apply CommRingCat.hom_ext
            apply ComplexProjectiveSpace.awayRingHom_ext k
            · intro c
              exact DFunLike.congr_fun
                (ComplexProjectiveSpace.degreeZero_ringHom_unique
                  ((evAway.comp (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ)
                      (MvPolynomial.X k))).comp
                    (HomogeneousLocalization.fromZeroRingHom
                      (ComplexProjectiveSpace.UniversalGrading n)
                      (Submonoid.powers (MvPolynomial.X k))))
                  ((ComplexProjectiveSpace.awayCoordinateEvaluation v k hvk).comp
                    (HomogeneousLocalization.fromZeroRingHom
                      (ComplexProjectiveSpace.UniversalGrading n)
                      (Submonoid.powers (MvPolynomial.X k))))) c
            · intro j
              change evAway (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ)
                  (MvPolynomial.X k) (ComplexProjectiveSpace.chartCoordinate k j)) =
                ComplexProjectiveSpace.awayCoordinateEvaluation v k hvk
                  (ComplexProjectiveSpace.chartCoordinate k j)
              unfold ComplexProjectiveSpace.chartCoordinate
              rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk (d := 1)
                  (r := MvPolynomial.X j)
                  (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
              erw [HomogeneousLocalization.Away.map_mk]
              simp only [evAway, RingHom.coe_comp, Function.comp_apply,
                HomogeneousLocalization.algebraMap_apply]
              rw [HomogeneousLocalization.Away.val_mk,
                Localization.awayLift_mk ev xk (Proj.gradedMap R ℂ (MvPolynomial.X j)) (v k)⁻¹
                  (by rw [hevk]; exact mul_inv_cancel₀ hvk) 1,
                Proj.gradedMap_X]
              simp [ev]
    · intro p d f hf
      have hp : p = PrimeSpectrum.mk (⊥ : Ideal ℂ) Ideal.isPrime_bot :=
        PrimeSpectrum.ext (@Ideal.eq_bot_of_prime ℂ _ p.asIdeal p.isPrime)
      let qSpec : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 xk)) :=
        PrimeSpectrum.mk (RingHom.ker evAway) (RingHom.ker_isPrime evAway)
      have hq : (Spec.map (CommRingCat.ofHom evAway)) p = qSpec := by
        rw [hp]
        apply PrimeSpectrum.ext
        change Ideal.comap evAway ⊥ = RingHom.ker evAway
        rfl
      change f ∈ (Proj.awayι 𝒜 xk hxk Nat.one_pos
          ((Spec.map (CommRingCat.ofHom evAway)) p)).asHomogeneousIdeal ↔ _
      rw [hq]
      let x : (Proj.basicOpen 𝒜 xk).toScheme :=
        (Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).inv qSpec
      have hqx : Proj.awayι 𝒜 xk hxk Nat.one_pos qSpec = x.1 := rfl
      have hxspec : (ProjectiveSpectrum.Proj.toSpec 𝒜 xk).base x = qSpec := by
        change (Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).hom
          ((Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).inv qSpec) = qSpec
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
        rfl
      let fraction : HomogeneousLocalization.NumDenSameDeg 𝒜 (.powers xk) :=
        ⟨d, ⟨f, hf⟩, ⟨xk ^ d, by simpa using SetLike.pow_mem_graded d hxk⟩, ⟨d, rfl⟩⟩
      rw [hqx, ← ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x fraction, hxspec]
      change _ ∈ RingHom.ker evAway ↔ _
      simp only [RingHom.mem_ker, evAway, RingHom.coe_comp, Function.comp_apply,
        HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk, fraction]
      rw [Localization.awayLift_mk ev xk f (v k)⁻¹
        (by rw [hevk]; exact mul_inv_cancel₀ hvk) d]
      constructor
      · intro hzero
        exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (inv_ne_zero hvk))
      · intro hzero
        rw [show ev f = 0 from hzero]
        simp
  obtain ⟨qC, hq_iso, hq_eval⟩ := hpoint
  let pt : ↥(Spec (CommRingCat.of ℂ)) := (IsLocalRing.closedPoint ℂ)
  set q := qC pt with hqdef
  -- q in image iff vector point in image
  have hrel : (q ∈ t ↔
      ComplexProjectiveSpace.vectorToComplexPoint v hv ∈ Set.range (Point.map j)) := by
    have hrange : Set.range (Point.map j) =
        {y | y.underlying ∈ Set.range j.left} :=
      ComplexPoint.range_map_of_closedImmersion j
    have hleft : (q ∈ t ↔ stdIso.hom q ∈ Set.range j.left) := by
      have key1 : ∀ y : ↥(ProjectiveSpace.{0, 0} (Fin (n + 1)) (Spec (CommRingCat.of ℂ))),
          stdIso.hom (stdIso.inv y) = y := by
        intro y
        rw [← Scheme.Hom.comp_apply, stdIso.inv_hom_id]
        rfl
      have key2 : ∀ y : ↥(Proj 𝒜), stdIso.inv (stdIso.hom y) = y := by
        intro y
        rw [← Scheme.Hom.comp_apply, stdIso.hom_inv_id]
        rfl
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hx' : stdIso.inv (j.left x) = q := by
          rw [Scheme.Hom.comp_apply] at hx
          exact hx
        have h2 : stdIso.hom (stdIso.inv (j.left x)) = stdIso.hom q :=
          congrArg stdIso.hom hx'
        rwa [key1] at h2
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have h3 : (j.left ≫ stdIso.inv) x = q := by
          rw [Scheme.Hom.comp_apply]
          rw [hx]
          exact key2 q
        exact h3
    have hunder : (ComplexProjectiveSpace.vectorToComplexPoint v hv).underlying =
        stdIso.hom q := by
      change ComplexProjectiveSpace.vectorToProjectiveSpace v hv pt = stdIso.hom q
      rw [← hq_iso]
      rw [Scheme.Hom.comp_apply]
    rw [hrange]
    simp only [Set.mem_setOf_eq]
    rw [hunder]
    exact hleft
  -- vanishing on v iff q in image
  have hvan : ((∀ f ∈ I, MvPolynomial.eval v f = 0) ↔ q ∈ t) := by
    have hqHom : q.asHomogeneousIdeal.toIdeal.IsHomogeneous 𝒜 :=
      q.asHomogeneousIdeal.isHomogeneous
    have hIhdef : Ih = ProjectiveSpectrum.vanishingIdeal (𝒜 := 𝒜) t := rfl
    have hIdef : I = Ih.toIdeal := rfl
    -- q in t iff I is contained in the prime of q
    have hle : (q ∈ t ↔ I ≤ q.asHomogeneousIdeal.toIdeal) := by
      have h1 : (q ∈ t ↔
          q ∈ ProjectiveSpectrum.zeroLocus 𝒜 (Ih : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
        rw [hIhdef, ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, htClosed.closure_eq]
      have hmem : (q ∈ ProjectiveSpectrum.zeroLocus 𝒜 (Ih : Set (MvPolynomial (Fin (n + 1)) ℂ)) ↔
          (Ih : Set (MvPolynomial (Fin (n + 1)) ℂ)) ⊆ q.asHomogeneousIdeal) :=
        ProjectiveSpectrum.mem_zeroLocus 𝒜 _ _
      have hsub : ((Ih : Set (MvPolynomial (Fin (n + 1)) ℂ)) ⊆ q.asHomogeneousIdeal ↔
          I ≤ q.asHomogeneousIdeal.toIdeal) := by
        constructor
        · intro h f hf
          exact h hf
        · intro h f hf
          exact h hf
      exact h1.trans (hmem.trans hsub)
    constructor
    · intro hzero
      by_contra hnot
      -- hzero : ∀ f∈I, eval=0 ; hnot : q∉t
      have hnotle : ¬ (I ≤ q.asHomogeneousIdeal.toIdeal) := fun hle' => hnot (hle.mpr hle')
      obtain ⟨f, hfI, hfQ⟩ : ∃ f ∈ I, f ∉ q.asHomogeneousIdeal.toIdeal := by
        by_contra hcon
        push_neg at hcon
        exact hnotle hcon
      -- some homogeneous component of f is not in qIdeal
      have hcomp : ∃ d : ℕ, (MvPolynomial.homogeneousComponent d f) ∉
          q.asHomogeneousIdeal.toIdeal := by
        by_contra hcon
        push_neg at hcon
        exact hfQ ((MvPolynomial.mem_iff_homogeneousComponent_mem hqHom f).mpr hcon)
      obtain ⟨d, hdQ⟩ := hcomp
      have hdI : (MvPolynomial.homogeneousComponent d f) ∈ I :=
        MvPolynomial.homogeneousComponent_mem_of_mem hIhom hfI d
      have hdhom : (MvPolynomial.homogeneousComponent d f).IsHomogeneous d :=
        MvPolynomial.homogeneousComponent_isHomogeneous d f
      have hd𝒜 : (MvPolynomial.homogeneousComponent d f) ∈ 𝒜 d :=
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdhom
      have hdeval : MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) ≠ 0 := by
        have hiff : (MvPolynomial.homogeneousComponent d f ∈ q.asHomogeneousIdeal ↔
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) = 0) :=
          hq_eval _ d _ hd𝒜
        intro hev
        exact hdQ (hiff.mpr hev)
      exact hdeval (hzero _ hdI)
    · intro hq f hf
      have hfQ : f ∈ q.asHomogeneousIdeal.toIdeal := hle.mp hq hf
      have hcompQ : ∀ d : ℕ, (MvPolynomial.homogeneousComponent d f) ∈
          q.asHomogeneousIdeal.toIdeal :=
        (MvPolynomial.mem_iff_homogeneousComponent_mem hqHom f).mp hfQ
      have hcompEval : ∀ d : ℕ,
          MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) = 0 := by
        intro d
        have hdhom : (MvPolynomial.homogeneousComponent d f).IsHomogeneous d :=
          MvPolynomial.homogeneousComponent_isHomogeneous d f
        have hd𝒜 : (MvPolynomial.homogeneousComponent d f) ∈ 𝒜 d :=
          (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdhom
        have hiff : (MvPolynomial.homogeneousComponent d f ∈ q.asHomogeneousIdeal ↔
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) = 0) :=
          hq_eval _ d _ hd𝒜
        exact hiff.mp (hcompQ d)
      have hsum : (∑ d ∈ Finset.range (f.totalDegree + 1),
          MvPolynomial.homogeneousComponent d f) = f :=
        MvPolynomial.sum_homogeneousComponent f
      calc
        MvPolynomial.eval v f = MvPolynomial.eval v
            (∑ d ∈ Finset.range (f.totalDegree + 1),
              MvPolynomial.homogeneousComponent d f) := by rw [hsum]
        _ = ∑ d ∈ Finset.range (f.totalDegree + 1),
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) := by
          rw [map_sum]
        _ = 0 := by simp [hcompEval]
  exact hvan.trans hrel

end HodgeAtoms

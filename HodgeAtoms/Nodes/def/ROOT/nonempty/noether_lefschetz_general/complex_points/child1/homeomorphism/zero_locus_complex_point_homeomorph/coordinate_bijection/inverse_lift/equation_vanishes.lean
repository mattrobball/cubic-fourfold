module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj.old_form

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A coordinate representative of a complex point on the cubic quotient satisfies its equation. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.inverse_lift.equation_vanishes"]
lemma cubicCoordinateInverseLift_equationVanishes
    {n d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    let A := MvPolynomial (Fin (n + 1)) ℂ
    let 𝒜 : ℕ → Submodule ℂ A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
    let S := scheme_hypersurface_subscheme A 𝒜 F d hhom
    let X : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (S.ι ≫ (relativeProjOverComplex A 𝒜).hom)
    ∀ (q : ComplexPoint X) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      q.left ≫ S.ι ≫
        @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) =
      ComplexProjectiveSpace.chartIntegralProj v hv →
      Projectivization.mk ℂ v hv ∈
        TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
  classical
  dsimp only
  intro q v hv hchart
  rw [TauCeti.complexProjectiveZeroLocus_mk_iff
    (fun _ => (MvPolynomial.mem_homogeneousSubmodule d F).mp hhom) v hv]
  intro _
  obtain ⟨i, hi⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
  -- Evaluation on the complex chart `D₊(Xᵢ)`, at the element `gradedMap (X i)`.
  set e := HomogeneousLocalization.Away.lift
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.eval v)
    (show IsUnit (MvPolynomial.eval v
      (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i))) by
      rw [Proj.gradedMap_X, MvPolynomial.eval_X]
      exact isUnit_iff_ne_zero.mpr hi) with he_def
  set t : Spec (CommRingCat.of ℂ) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    Spec.map (CommRingCat.ofHom e) ≫
      Proj.awayι _ (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i))
        ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) zero_lt_one with ht_def
  have he_mk : ∀ (k : ℕ) (r : MvPolynomial (Fin (n + 1)) ℂ)
      (hr : r ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k),
      e (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) k r (by simpa using hr)) =
        MvPolynomial.eval v r * (v i)⁻¹ ^ k := by
    intro k r hr
    simp [he_def, Proj.gradedMap_X, inv_pow]
  have he_const : ∀ a : ℂ,
      e (algebraMap ℂ (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i))) a) = a := by
    intro a
    have hmk : algebraMap ℂ (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)
          (MvPolynomial.X i))) a =
        HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
            (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) 0
          (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ) a)
          (by simpa using (SetLike.algebraMap_mem_graded
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) a)) :=
      (HomogeneousLocalization.Away.mk_zero_eq_algebraMap
        ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
          (ULift.algebra' ℤ ℂ)).map_mem
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) a).symm
    rw [hmk, he_mk 0 (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ) a)
      (SetLike.algebraMap_mem_graded _ a)]
    simp
  have he_id : e.comp (algebraMap ℂ (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i)))) = RingHom.id ℂ :=
    RingHom.ext he_const
  -- The complex chart point and the integral chart point have the same ring map.
  have hring : e.comp (HomogeneousLocalization.Away.map
        (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)) (MvPolynomial.X i)) =
      ComplexProjectiveSpace.awayCoordinateEvaluation v i hi := by
    apply ComplexProjectiveSpace.awayRingHom_ext i
    · intro a
      exact DFunLike.congr_fun (ComplexProjectiveSpace.degreeZero_ringHom_unique
        ((e.comp (HomogeneousLocalization.Away.map
          (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)) (MvPolynomial.X i))).comp
          (HomogeneousLocalization.fromZeroRingHom
            (ComplexProjectiveSpace.UniversalGrading n)
            (Submonoid.powers (MvPolynomial.X i :
              ComplexProjectiveSpace.UniversalRing n))))
        ((ComplexProjectiveSpace.awayCoordinateEvaluation v i hi).comp
          (HomogeneousLocalization.fromZeroRingHom
            (ComplexProjectiveSpace.UniversalGrading n)
            (Submonoid.powers (MvPolynomial.X i :
              ComplexProjectiveSpace.UniversalRing n))))) a
    · intro j
      show e (HomogeneousLocalization.Away.map
          (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)) (MvPolynomial.X i)
          (ComplexProjectiveSpace.chartCoordinate i j)) =
        ComplexProjectiveSpace.awayCoordinateEvaluation v i hi
          (ComplexProjectiveSpace.chartCoordinate i j)
      change e (HomogeneousLocalization.Away.map
          (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ))
          (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk (ComplexProjectiveSpace.UniversalGrading n)
            (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i) 1
            (MvPolynomial.X j)
            (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j))) =
        ComplexProjectiveSpace.awayCoordinateEvaluation v i hi
          (ComplexProjectiveSpace.chartCoordinate i j)
      unfold ComplexProjectiveSpace.chartCoordinate
      rw [HomogeneousLocalization.Away.map_mk]
      simp only [Proj.gradedMap_X]
      rw [he_mk 1 (MvPolynomial.X j)
          (by simpa using MvPolynomial.isHomogeneous_X ℂ j),
        ComplexProjectiveSpace.awayCoordinateEvaluation_mk v i hi 1 (MvPolynomial.X j)
          (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)]
      simp [ComplexProjectiveSpace.coordinateEvaluationHom_X]
  have hsqr := (@Proj.isPullback_awayι_projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
    (ULift.algebra' ℤ ℂ) i).w
  have ht_chart : t ≫
      @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) =
      ComplexProjectiveSpace.chartIntegralProj v hv := by
    rw [ht_def, Category.assoc, ← hsqr, ← Category.assoc, ← Spec.map_comp]
    simp only [← CommRingCat.ofHom_comp, hring]
    rw [ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv i hi]
    rfl
  -- Both `p` and `t` lie over the identity of `Spec ℂ`.
  have hproj : Proj.projToSpec (Fin (n + 1)) ℂ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
    rw [AlgebraicGeometry.Proj.toSpecCoeff_def, AlgebraicGeometry.Proj.projToSpec]
  have hrel : (relativeProjOverComplex (MvPolynomial (Fin (n + 1)) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).hom =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
    rw [← Over.mk_hom (f := Proj.toSpecCoeff
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))]
    congr 1
  have hp_spec : (q.left ≫ (scheme_hypersurface_subscheme
      (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      F d hhom).ι) ≫ Proj.projToSpec (Fin (n + 1)) ℂ =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
    have hqw := q.w
    simp only [Over.mk_hom] at hqw
    have step1 : (q.left ≫ (scheme_hypersurface_subscheme
        (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        F d hhom).ι) ≫ (relativeProjOverComplex (MvPolynomial (Fin (n + 1)) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).hom =
        𝟙 (Spec (CommRingCat.of ℂ)) := by
      calc (q.left ≫ (scheme_hypersurface_subscheme
            (MvPolynomial (Fin (n + 1)) ℂ)
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F d hhom).ι) ≫
            (relativeProjOverComplex (MvPolynomial (Fin (n + 1)) ℂ)
              (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).hom =
          q.left ≫ (scheme_hypersurface_subscheme
            (MvPolynomial (Fin (n + 1)) ℂ)
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F d hhom).ι ≫
            (relativeProjOverComplex (MvPolynomial (Fin (n + 1)) ℂ)
              (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).hom :=
        Category.assoc _ _ _
        _ = 𝟙 (Spec (CommRingCat.of ℂ)) := hqw
    rw [hproj, ← hrel]
    exact step1
  have ht_spec : t ≫ Proj.projToSpec (Fin (n + 1)) ℂ =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [ht_def, Category.assoc, Proj.awayι_projToSpec, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
  have hp_eq_t : q.left ≫ (scheme_hypersurface_subscheme
      (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      F d hhom).ι = t := by
    apply (@Proj.isPullback_projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
      (ULift.algebra' ℤ ℂ)).hom_ext
    · rw [hp_spec, ht_spec]
    · simp only [Category.assoc] at hchart ⊢
      rw [hchart, ht_chart]
  -- The hypersurface point misses `D₊(F)`.
  have hF0 : (SchemeHypersurfaceSubscheme.quotientMap
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F d hhom) F = 0 := by
    show Ideal.Quotient.mk (Ideal.span {F}) F = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
  letI : GradedRing (schemeHypersurfaceIdeal
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F d hhom).quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (schemeHypersurfaceIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        F d hhom).toIdeal
      (schemeHypersurfaceIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        F d hhom).isHomogeneous
  have hιpre : (scheme_hypersurface_subscheme
      (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      F d hhom).ι ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F = ⊥ := by
    rw [scheme_hypersurface_subscheme_ι_eq_proj_map, Proj.map_preimage_basicOpen, hF0,
      Proj.basicOpen_zero]
  have hp_empty : (q.left ≫ (scheme_hypersurface_subscheme
      (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      F d hhom).ι) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F = ⊥ := by
    rw [Scheme.Hom.comp_preimage, hιpre]
    simp
  have ht_empty : t ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F = ⊥ := by
    rw [← hp_eq_t]
    exact hp_empty
  have ht_pre : t ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F =
      PrimeSpectrum.basicOpen (e (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) d F (by simpa using hhom))) := by
    rw [ht_def, Scheme.Hom.comp_preimage,
      show Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i))
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) hhom) from
        Proj.awayι_preimage_basicOpen
          (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (f := @Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) (MvPolynomial.X i)) (g := F)
          (m := 1) (m' := d)
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) zero_lt_one hhom hd,
      SpecMap_preimage_basicOpen,
      show HomogeneousLocalization.Away.isLocalizationElem
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) hhom =
        HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) d F (by simpa using hhom) by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.isLocalizationElem]]
    simp only [CommRingCat.hom_ofHom]
    rfl
  -- Emptiness at the zero prime forces `eval v F = 0`.
  by_contra hne
  have hval : e (HomogeneousLocalization.Away.mk
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
        (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) d F (by simpa using hhom)) ≠ 0 := by
    rw [he_mk d F hhom]
    exact mul_ne_zero hne (pow_ne_zero d (inv_ne_zero hi))
  have hmem : (⊥ : PrimeSpectrum ℂ) ∈ t ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) F := by
    rw [ht_pre]
    change e (HomogeneousLocalization.Away.mk
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      ((@Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ)).map_mem
        (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)) d F (by simpa using hhom)) ∉
      (⊥ : PrimeSpectrum ℂ).asIdeal
    simp [hval]
  rw [ht_empty] at hmem
  exact hmem

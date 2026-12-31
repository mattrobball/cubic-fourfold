module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.good_line_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_minors_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.RingTheory.Spectrum.Prime.Topology

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- Every point of a scheme `T` over `Spec ℂ` has an open affine neighborhood `Spec A` over
which the two components of a morphism to the complement of the diagonal in `P^5 × P^5` are
the homogeneous-coordinate points of two families of generators with the first family
normalized to a single entry `1` at some index `i`, the `(i, j)` minor of the two families a
unit, and the structure morphism of `Spec A` over `Spec ℂ` the spectrum of the algebra map. -/
theorem exists_affine_normalForm_neighborhood
    {T : Scheme.{0}} (s : T ⟶ Spec (CommRingCat.of ℂ))
    (w : T ⟶ Inc) (hw : w ≫ structureInc = s) (t : T) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
      (u : Spec (CommRingCat.of A) ⟶ T) (_ : IsOpenImmersion u),
      t ∈ Set.range u ∧
      u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      ∃ (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
        (hy : Ideal.span (Set.range y) = ⊤) (i j : Fin 6) (hxi : x i = 1)
        (d : Aˣ) (hd : (d : A) = y j - x j * y i),
        u ≫ w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
          projectiveCoordinatePoint (R := ℂ) x hx ∧
        u ≫ w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
          projectiveCoordinatePoint (R := ℂ) y hy := by
  classical
  let p₀ : T ⟶ P5 := w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5
  let p₁ : T ⟶ P5 := w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5
  -- the standard charts cover `P^5`
  have htop : ⨆ k : Fin 6, p5ChartOpen k = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    let z' := pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)))) z
    have hzz : z' ∈ ⨆ i : Fin 6, Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) (MvPolynomial.X i) := by
      have hiSup : ⨆ i : Fin 6, Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) (MvPolynomial.X i) = ⊤ := by
        refine Proj.iSup_basicOpen_eq_top'
          (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
          (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) (ULift.{0, 0} ℤ))
          (fun i => ⟨1, isHomogeneous_X _ i⟩) ?_
        rw [eq_top_iff]
        intro q _
        clear ‹q ∈ ⊤›
        induction q using MvPolynomial.induction_on with
        | C r =>
          have hmem : MvPolynomial.C r ∈
              MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 0 := isHomogeneous_C _ r
          exact Subalgebra.algebraMap_mem _
            (⟨MvPolynomial.C r, hmem⟩ :
              MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 0)
        | add p₁ p₂ hp₁ hp₂ => exact Subalgebra.add_mem _ hp₁ hp₂
        | mul_X p₁ i hp₁ => exact Subalgebra.mul_mem _ hp₁ (Algebra.subset_adjoin ⟨i, rfl⟩)
      rw [hiSup]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hzz
    refine ⟨i, ?_⟩
    rw [p5ChartOpen_def]
    exact hi
  have hcov₀ : ⨆ k : Fin 6, p₀ ⁻¹ᵁ p5ChartOpen k = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, htop, Scheme.Hom.preimage_top]
  have hcov₁ : ⨆ k : Fin 6, p₁ ⁻¹ᵁ p5ChartOpen k = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, htop, Scheme.Hom.preimage_top]
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp (show t ∈
    ⨆ k : Fin 6, p₀ ⁻¹ᵁ p5ChartOpen k from by rw [hcov₀]; trivial)
  obtain ⟨j₀, hj₀⟩ := TopologicalSpace.Opens.mem_iSup.mp (show t ∈
    ⨆ k : Fin 6, p₁ ⁻¹ᵁ p5ChartOpen k from by rw [hcov₁]; trivial)
  set O : T.Opens := p₀ ⁻¹ᵁ p5ChartOpen i₀ ⊓ p₁ ⁻¹ᵁ p5ChartOpen j₀ with hO
  obtain ⟨W, hWaff, htW, hWO⟩ :=
    exists_isAffineOpen_mem_and_subset (X := T) (x := t) (U := O) ⟨hi₀, hj₀⟩
  -- the coordinate ring of `W`
  let B := Γ(T, W)
  let : Algebra ℂ B := s.sectionsAlgebra W
  have hp₀b : p₀ ≫ incidenceToBaseP5 = s := hw
  have hp₁b : p₁ ≫ incidenceToBaseP5 = s := by
    rw [show p₁ ≫ incidenceToBaseP5 = p₀ ≫ incidenceToBaseP5 from ?_]
    · exact hp₀b
    · show w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 =
        w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5
      rw [show pullback.snd incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 =
          pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 from pullback.condition.symm]
  have hpW : (hWaff.fromSpec ≫ p₀) ≫ incidenceToBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [Category.assoc hWaff.fromSpec p₀ incidenceToBaseP5, hp₀b]
    exact Scheme.Hom.fromSpec_toSpec (π := s) hWaff
  have hqW : (hWaff.fromSpec ≫ p₁) ≫ incidenceToBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [Category.assoc hWaff.fromSpec p₁ incidenceToBaseP5, hp₁b]
    exact Scheme.Hom.fromSpec_toSpec (π := s) hWaff
  -- normalized coordinates over `W`
  have hD₀ : (hWaff.fromSpec ≫ p₀ ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6)
        (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
        (MvPolynomial.X i₀) = ⊤ := by
    have hpre : (hWaff.fromSpec ≫ p₀) ⁻¹ᵁ p5ChartOpen i₀ = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hxW : hWaff.fromSpec x ∈ W := by
        have hmem : hWaff.fromSpec x ∈ Set.range hWaff.fromSpec := ⟨x, rfl⟩
        simpa [IsAffineOpen.range_fromSpec hWaff] using hmem
      have hxO : hWaff.fromSpec x ∈ O := (hWO hxW)
      rw [hO] at hxO
      exact hxO.1
    rw [p5ChartOpen_def] at hpre
    erw [Scheme.Hom.comp_preimage] at hpre
    erw [Scheme.Hom.comp_preimage]
    exact hpre
  obtain ⟨x₀, hx₀i, ⟨hx₀span, hx₀pt⟩, -⟩ :=
    projective_chart_normalized_point (R := ℂ) (A := B) (ι := Fin 6) i₀
      (hWaff.fromSpec ≫ p₀) hpW hD₀
  have hD₁ : (hWaff.fromSpec ≫ p₁ ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6)
        (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
        (MvPolynomial.X j₀) = ⊤ := by
    have hpre : (hWaff.fromSpec ≫ p₁) ⁻¹ᵁ p5ChartOpen j₀ = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hxW : hWaff.fromSpec x ∈ W := by
        have hmem : hWaff.fromSpec x ∈ Set.range hWaff.fromSpec := ⟨x, rfl⟩
        simpa [IsAffineOpen.range_fromSpec hWaff] using hmem
      have hxO : hWaff.fromSpec x ∈ O := (hWO hxW)
      rw [hO] at hxO
      exact hxO.2
    rw [p5ChartOpen_def] at hpre
    erw [Scheme.Hom.comp_preimage] at hpre
    erw [Scheme.Hom.comp_preimage]
    exact hpre
  obtain ⟨y₀, hy₀j, ⟨hy₀span, hy₀pt⟩, -⟩ :=
    projective_chart_normalized_point (R := ℂ) (A := B) (ι := Fin 6) j₀
      (hWaff.fromSpec ≫ p₁) hqW hD₁
  -- the minors of the two coordinate families generate the unit ideal
  have hminorTop : Ideal.span (Set.range fun p' : {p' : Fin 6 × Fin 6 // p'.1 ≠ p'.2} =>
      x₀ p'.1.1 * y₀ p'.1.2 - x₀ p'.1.2 * y₀ p'.1.1) = ⊤ := by
    have hg : hWaff.fromSpec ≫ w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
        projectiveCoordinatePoint (R := ℂ) x₀ hx₀span := hx₀pt
    have hg' : hWaff.fromSpec ≫ w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
        projectiveCoordinatePoint (R := ℂ) y₀ hy₀span := hy₀pt
    exact incidence_coordinate_minors_top (R := ℂ) x₀ y₀ hx₀span hy₀span
      (hWaff.fromSpec ≫ w) hg hg'
  -- the prime of `B` under `t`
  obtain ⟨q_t, hq_t⟩ : ∃ q_t : PrimeSpectrum B, hWaff.fromSpec q_t = t := by
    have hmem : t ∈ Set.range hWaff.fromSpec := by
      rw [IsAffineOpen.range_fromSpec hWaff]; exact htW
    exact hmem
  -- some minor does not lie in `q_t`
  obtain ⟨p, q, hpq, hm'⟩ : ∃ (p q : Fin 6), p ≠ q ∧
      x₀ p * y₀ q - x₀ q * y₀ p ∉ q_t.asIdeal := by
    by_contra hcon
    apply q_t.isPrime.ne_top
    have hle : Ideal.span (Set.range fun p' : {p' : Fin 6 × Fin 6 // p'.1 ≠ p'.2} =>
        x₀ p'.1.1 * y₀ p'.1.2 - x₀ p'.1.2 * y₀ p'.1.1) ≤ q_t.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨p', rfl⟩
      by_contra hm''
      exact hcon ⟨p'.1.1, p'.1.2, p'.2, hm''⟩
    rw [hminorTop] at hle
    exact top_le_iff.mp hle
  -- the finishing step, once the localizing element `r` is fixed
  have key : ∀ (i j : Fin 6) (r : B) (_ : r ∉ q_t.asIdeal)
      (_ : IsUnit (algebraMap B (Localization.Away r) (x₀ i)))
      (_ : IsUnit (algebraMap B (Localization.Away r) (x₀ i * y₀ j - x₀ j * y₀ i))),
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
        (u : Spec (CommRingCat.of A) ⟶ T) (_ : IsOpenImmersion u),
        t ∈ Set.range u ∧
        u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
        ∃ (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
          (hy : Ideal.span (Set.range y) = ⊤) (i' j' : Fin 6) (hxi : x i' = 1)
          (d : Aˣ) (hd : (d : A) = y j' - x j' * y i'),
          u ≫ w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
            projectiveCoordinatePoint (R := ℂ) x hx ∧
          u ≫ w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
            projectiveCoordinatePoint (R := ℂ) y hy := by
    intro i j r hr hxiA hmA
    let A := Localization.Away r
    letI : Algebra ℂ A := ((algebraMap B A).comp (algebraMap ℂ B)).toAlgebra
    let u : Spec (CommRingCat.of A) ⟶ T :=
      Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ hWaff.fromSpec
    have huOI : IsOpenImmersion u := by infer_instance
    have hu : u = Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ hWaff.fromSpec := rfl
    have hus : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      rw [hu, Category.assoc, Scheme.Hom.fromSpec_toSpec (π := s) hWaff,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hut : t ∈ Set.range u := by
      have hbasic : q_t ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum B)) :=
        SetLike.mem_coe.mpr ((PrimeSpectrum.mem_basicOpen r q_t).mpr hr)
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at hbasic
      obtain ⟨q', hq'⟩ := hbasic
      refine ⟨q', ?_⟩
      calc u q' = hWaff.fromSpec ((Spec.map (CommRingCat.ofHom (algebraMap B A))) q') :=
            Scheme.Hom.comp_apply _ _ _
        _ = hWaff.fromSpec (PrimeSpectrum.comap (algebraMap B A) q') := rfl
        _ = hWaff.fromSpec q_t := by rw [hq']
        _ = t := hq_t
    -- the image of a generating family under `algebraMap B A` generates
    have himg : ∀ (z : Fin 6 → B), Ideal.span (Set.range z) = ⊤ →
        Ideal.span (Set.range fun k => algebraMap B A (z k)) = ⊤ := by
      intro z hz
      have hmap : Ideal.map (algebraMap B A) (Ideal.span (Set.range z)) = ⊤ := by
        rw [hz]; exact Ideal.map_top _
      rw [Ideal.map_span] at hmap
      have him : (algebraMap B A) '' Set.range z =
          Set.range fun k => algebraMap B A (z k) := by
        ext u
        constructor
        · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨z k, ⟨k, rfl⟩, rfl⟩
      rwa [him] at hmap
    have hximg : Ideal.span (Set.range fun k => algebraMap B A (x₀ k)) = ⊤ :=
      himg x₀ hx₀span
    have hyimg : Ideal.span (Set.range fun k => algebraMap B A (y₀ k)) = ⊤ :=
      himg y₀ hy₀span
    -- the coordinates over `A`
    let xin : Fin 6 → A := fun k => algebraMap B A (x₀ k)
    let e : Aˣ := hxiA.unit
    have he : (↑e : A) = algebraMap B A (x₀ i) := hxiA.unit_spec
    let x : Fin 6 → A := fun k => (↑e⁻¹ : A) * xin k
    let y : Fin 6 → A := fun k => algebraMap B A (y₀ k)
    have hcancel : (↑e⁻¹ : A) * algebraMap B A (x₀ i) = 1 := by
      rw [← he]; exact Units.inv_mul e
    have hxi : x i = 1 := by
      show (↑e⁻¹ : A) * algebraMap B A (x₀ i) = 1
      exact hcancel
    have hx : Ideal.span (Set.range x) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) = x i := hxi.symm
      rw [h1]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hy : Ideal.span (Set.range y) = ⊤ := hyimg
    let d : Aˣ := e⁻¹ * hmA.unit
    have hd : (d : A) = y j - x j * y i := by
      have hmi : (↑hmA.unit : A) = algebraMap B A (x₀ i * y₀ j - x₀ j * y₀ i) :=
        hmA.unit_spec
      have heq : (d : A) = (↑e⁻¹ : A) * ↑hmA.unit := Units.val_mul e⁻¹ hmA.unit
      rw [heq, hmi, map_sub, map_mul, map_mul]
      have hxj : x j = (↑e⁻¹ : A) * algebraMap B A (x₀ j) := rfl
      have hyi : y i = algebraMap B A (y₀ i) := rfl
      have hyj : y j = algebraMap B A (y₀ j) := rfl
      rw [hxj, hyi, hyj]
      calc (↑e⁻¹ : A) * (algebraMap B A (x₀ i) * algebraMap B A (y₀ j) -
              algebraMap B A (x₀ j) * algebraMap B A (y₀ i))
          = (↑e⁻¹ : A) * algebraMap B A (x₀ i) * algebraMap B A (y₀ j) -
              (↑e⁻¹ : A) * algebraMap B A (x₀ j) * algebraMap B A (y₀ i) := by ring
        _ = algebraMap B A (y₀ j) -
              (↑e⁻¹ : A) * algebraMap B A (x₀ j) * algebraMap B A (y₀ i) := by
            rw [hcancel, one_mul]
    -- the points are the coordinate points over `A`
    let fBA : B →ₐ[ℂ] A :=
      { toRingHom := algebraMap B A
        commutes' := fun c => rfl }
    have hp₀A : Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫
        projectiveCoordinatePoint (R := ℂ) x₀ hx₀span =
        projectiveCoordinatePoint (R := ℂ) xin hximg :=
      projectiveCoordinatePoint_map (R := ℂ) fBA x₀ hx₀span hximg
    have hp₁A : Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫
        projectiveCoordinatePoint (R := ℂ) y₀ hy₀span =
        projectiveCoordinatePoint (R := ℂ) y hy :=
      projectiveCoordinatePoint_map (R := ℂ) fBA y₀ hy₀span hy
    have hp₀u : u ≫ p₀ = projectiveCoordinatePoint (R := ℂ) x hx := by
      have hu : u = Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ hWaff.fromSpec := rfl
      rw [hu, Category.assoc, hx₀pt, hp₀A]
      exact projectiveCoordinatePoint_eq_of_unit_rescaling (R := ℂ) xin x hximg hx e
        (fun k => by
          show xin k = (↑e : A) * x k
          have hinv : (↑e : A) * ↑e⁻¹ = 1 := Units.mul_inv e
          rw [show x k = (↑e⁻¹ : A) * xin k from rfl, ← mul_assoc, hinv, one_mul])
    have hp₁u : u ≫ p₁ = projectiveCoordinatePoint (R := ℂ) y hy := by
      have hu : u = Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ hWaff.fromSpec := rfl
      rw [hu, Category.assoc, hy₀pt, hp₁A]
    exact ⟨A, inferInstance, inferInstance, u, huOI, hut, hus,
      ⟨x, y, hx, hy, i, j, hxi, d, hd, hp₀u, hp₁u⟩⟩
  -- split the two cases according to which coordinate does not vanish at `q_t`
  by_cases hx0p : x₀ p ∈ q_t.asIdeal
  · -- case 2: keep the index `q`, whose coordinate at `q_t` does not vanish
    have hx0q : x₀ q ∉ q_t.asIdeal := by
      intro h
      apply hm'
      have h1 : x₀ p * y₀ q ∈ q_t.asIdeal := Ideal.mul_mem_right (y₀ q) _ hx0p
      have h2 : x₀ q * y₀ p ∈ q_t.asIdeal := Ideal.mul_mem_right (y₀ p) _ h
      exact Ideal.sub_mem _ h1 h2
    have hm'' : x₀ q * y₀ p - x₀ p * y₀ q ∉ q_t.asIdeal := by
      intro h
      apply hm'
      have hneg := q_t.asIdeal.neg_mem h
      convert hneg using 1
      ring
    have hr' : x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q) ∉ q_t.asIdeal := by
      intro h
      rcases q_t.isPrime.mem_or_mem h with h1 | h2
      · exact hx0q h1
      · exact hm'' h2
    have hxiA' : IsUnit (algebraMap B (Localization.Away
        (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q))) (x₀ q)) := by
      have hrr : IsUnit (algebraMap B (Localization.Away
          (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q)))
          (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q))) :=
        IsLocalization.map_units _ ⟨x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q),
          Submonoid.mem_powers _⟩
      exact isUnit_of_mul_isUnit hrr
    have hmA' : IsUnit (algebraMap B (Localization.Away
        (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q)))
        (x₀ q * y₀ p - x₀ p * y₀ q)) := by
      have hrr : IsUnit (algebraMap B (Localization.Away
          (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q)))
          ((x₀ q * y₀ p - x₀ p * y₀ q) * x₀ q)) := by
        rw [mul_comm (x₀ q * y₀ p - x₀ p * y₀ q) (x₀ q)]
        exact IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
      exact isUnit_of_mul_isUnit hrr
    exact key q p (x₀ q * (x₀ q * y₀ p - x₀ p * y₀ q)) hr' hxiA' hmA'
  · -- case 1: keep the index `p`
    have hm'' : x₀ p * y₀ q - x₀ q * y₀ p ∉ q_t.asIdeal := hm'
    have hr' : x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p) ∉ q_t.asIdeal := by
      intro h
      rcases q_t.isPrime.mem_or_mem h with h1 | h2
      · exact hx0p h1
      · exact hm'' h2
    have hxiA' : IsUnit (algebraMap B (Localization.Away
        (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p))) (x₀ p)) := by
      have hrr : IsUnit (algebraMap B (Localization.Away
          (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p)))
          (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p))) :=
        IsLocalization.map_units _ ⟨x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p),
          Submonoid.mem_powers _⟩
      exact isUnit_of_mul_isUnit hrr
    have hmA' : IsUnit (algebraMap B (Localization.Away
        (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p)))
        (x₀ p * y₀ q - x₀ q * y₀ p)) := by
      have hrr : IsUnit (algebraMap B (Localization.Away
          (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p)))
          ((x₀ p * y₀ q - x₀ q * y₀ p) * x₀ p)) := by
        rw [mul_comm (x₀ p * y₀ q - x₀ q * y₀ p) (x₀ p)]
        exact IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
      exact isUnit_of_mul_isUnit hrr
    exact key p q (x₀ p * (x₀ p * y₀ q - x₀ q * y₀ p)) hr' hxiA' hmA'

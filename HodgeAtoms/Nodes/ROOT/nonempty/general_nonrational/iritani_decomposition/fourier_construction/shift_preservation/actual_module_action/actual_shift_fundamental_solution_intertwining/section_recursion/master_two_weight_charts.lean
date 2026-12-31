module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_projlin
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pr[" n "]" => (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S) : Over S)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonempty open subset of a complex scheme locally of finite type contains a complex
point. -/
theorem masterTwoWeight_exists_point_mem {X : Over S} [LocallyOfFiniteType X.hom]
    (O : X.left.Opens) (hO : (O : Set X.left).Nonempty) :
    ∃ p : ComplexPoint X, p.underlying ∈ O := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hO O.isOpen.isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint X.hom x hxc) (pointOfClosedPoint_comp X.hom x hxc), ?_⟩
  have h : pointOfClosedPoint X.hom x hxc (IsLocalRing.closedPoint ℂ) = x :=
    pointOfClosedPoint_apply X.hom x hxc _
  change pointOfClosedPoint X.hom x hxc (IsLocalRing.closedPoint ℂ) ∈ O
  rw [h]
  exact hx

/-- Two open subsets of a complex scheme locally of finite type agree if they contain the same
complex points. -/
theorem masterTwoWeight_opens_ext {X : Over S} [LocallyOfFiniteType X.hom] {O O' : X.left.Opens}
    (h : ∀ p : ComplexPoint X, p.underlying ∈ O ↔ p.underlying ∈ O') : O = O' := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have key : ∀ x ∈ closedPoints X.left, x ∈ O ↔ x ∈ O' := by
    intro x hxc
    have hx : pointOfClosedPoint X.hom x hxc (IsLocalRing.closedPoint ℂ) = x :=
      pointOfClosedPoint_apply X.hom x hxc _
    have := h (Over.homMk (pointOfClosedPoint X.hom x hxc) (pointOfClosedPoint_comp X.hom x hxc))
    change pointOfClosedPoint X.hom x hxc (IsLocalRing.closedPoint ℂ) ∈ O ↔
      pointOfClosedPoint X.hom x hxc (IsLocalRing.closedPoint ℂ) ∈ O' at this
    rwa [hx] at this
  have hle : ∀ {A B : X.left.Opens}, (∀ x ∈ closedPoints X.left, x ∈ A → x ∈ B) → A ≤ B := by
    intro A B hAB
    by_contra hn
    obtain ⟨y, hyA, hyB⟩ := Set.not_subset.mp hn
    obtain ⟨x, ⟨hxA, hxB⟩, hxc⟩ := nonempty_inter_closedPoints
      (Z := (A : Set X.left) ∩ (B : Set X.left)ᶜ) ⟨y, hyA, hyB⟩
      (A.isOpen.isLocallyClosed.inter B.isOpen.isClosed_compl.isLocallyClosed)
    exact hxB (hAB x hxc hxA)
  exact le_antisymm (hle fun x hx => (key x hx).mp) (hle fun x hx => (key x hx).mpr)

/-- Two functions on an open subset of a reduced complex scheme locally of finite type agree if
they have the same values at complex points. -/
theorem masterTwoWeight_section_ext {X : Over S} [LocallyOfFiniteType X.hom] [IsReduced X.left]
    {U : X.left.Opens} (s t : Γ(X.left, U))
    (h : ∀ p : ComplexPoint X, p.underlying ∈ U → Point.evaluate U s p = Point.evaluate U t p) :
    s = t := by
  rw [← sub_eq_zero, ← basicOpen_eq_bot_iff]
  by_contra hne
  obtain ⟨p, hp⟩ := masterTwoWeight_exists_point_mem (X.left.basicOpen (s - t))
    ((X.left.basicOpen (s - t)).ne_bot_iff_nonempty.mp hne)
  have hpU : p.underlying ∈ U := X.left.basicOpen_le _ hp
  refine (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (s - t) p hpU).mp hp ?_
  have h1 := complexPoint_top_le_preimage p hpU
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective
  have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (h p hpU)
  rw [complexPoint_inv_evaluate_eq_appLE U s p h1, complexPoint_inv_evaluate_eq_appLE U t p h1]
    at h2
  refine (complexPoint_inv_evaluate_eq_appLE U (s - t) p h1).trans ?_
  refine (map_sub _ _ _).trans ?_
  refine (sub_eq_zero.mpr h2).trans (map_zero (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).symm

/-- A complex point of a scheme over projective space with coordinates `v` lies in the chart of
the coordinate `a` exactly when `v a` is not zero, and there a homogeneous fraction with
numerator `P` of degree `k` takes the value `P(v) / v_a^k`. -/
theorem masterTwoWeight_proj_evaluate {Z : Over S} {n : ℕ} (i : Z ⟶ Pr[n]) (a : Fin (n + 1))
    (p : ComplexPoint Z) (v : CoordinateSpace n) (hv : v ≠ 0)
    (h : Point.map i p = vectorToComplexPoint v hv) :
    (p.underlying ∈ (i.left ≫ (projectiveSpaceProjIso (Fin (n + 1)) ℂ).inv) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) ↔ v a ≠ 0) ∧
      (v a ≠ 0 → ∀ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
        (hP : P ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (k • 1)),
        Point.evaluate _ ((i.left ≫ (projectiveSpaceProjIso (Fin (n + 1)) ℂ).inv).app
          (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a))
          ((Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_homogeneousSubmodule a) k P hP))) p *
          v a ^ k = eval v P) := by
  set j := i.left ≫ (projectiveSpaceProjIso (Fin (n + 1)) ℂ).inv with hj
  have hspan := masterTwoWeight_span_eq_top hv
  have hpj : p.left ≫ j = Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (n + 1)) ℂ)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp (eval₂Hom (algebraMap ℂ ℂ) v))
      (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := ℂ) v hspan) := by
    rw [← projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv v hspan,
      ← masterTwoWeight_vectorToComplexPoint_eq v hv, ← h, hj, ← Category.assoc]
    rfl
  have hmemiff : p.underlying ∈
      j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) ↔ v a ≠ 0 := by
    have h1 : p.underlying ∈ j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) ↔
        IsLocalRing.closedPoint ℂ ∈
          (p.left ≫ j) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) := Iff.rfl
    rw [h1, hpj, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      (X_mem_homogeneousSubmodule a)]
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp
        (eval₂Hom (algebraMap ℂ ℂ) v)) (X a) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v a) := by simp
    have hb : ∀ c : ℂ, IsLocalRing.closedPoint ℂ ∈
        Scheme.basicOpen S ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) ↔ c ≠ 0 := by
      intro c
      rw [basicOpen_eq_of_affine]
      change c ∉ IsLocalRing.maximalIdeal ℂ ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]
    rw [h2]
    exact hb (v a)
  refine ⟨hmemiff, ?_⟩
  · intro ha k P hP
    have hu : IsUnit (eval₂Hom (algebraMap ℂ ℂ) v (X a)) := by simpa using ha
    have hfmap : (HomogeneousIdeal.irrelevant
        (homogeneousSubmodule (Fin (n + 1)) ℂ)).toIdeal.map (eval₂Hom (algebraMap ℂ ℂ) v) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X ℂ a))) hu
    have hpj' : p.left ≫ j = Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.lift (homogeneousSubmodule (Fin (n + 1)) ℂ)
          (eval₂Hom (algebraMap ℂ ℂ) v) hu)) ≫
        Proj.awayι _ (X a) (X_mem_homogeneousSubmodule a) one_pos :=
      hpj.trans (Proj.fromOfGlobalSections_Spec_eq_awayLift _ hfmap one_pos _ hu)
    have key : ∀ (f : S ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
        (ρ : HomogeneousLocalization.Away (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) →+* ℂ)
        (_ : f = Spec.map (CommRingCat.ofHom ρ) ≫
          Proj.awayι _ (X a) (X_mem_homogeneousSubmodule a) one_pos)
        (h : (⊤ : Scheme.Opens S) ≤ f ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)) (x),
        f.appLE _ ⊤ h ((Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)).hom x) =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (ρ x) := by
      rintro f ρ rfl h x
      refine (Proj.comp_awayι_appLE_awayToSection _ _ _ h x).trans ?_
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ))) x).symm
    have hmem : p.underlying ∈
        j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) := hmemiff.mpr ha
    have hle := complexPoint_top_le_preimage p hmem
    have hev : Point.evaluate _ (j.app
          (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a))
          ((Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_homogeneousSubmodule a) k P hP))) p =
        HomogeneousLocalization.Away.lift (homogeneousSubmodule (Fin (n + 1)) ℂ)
          (eval₂Hom (algebraMap ℂ ℂ) v) hu
          (HomogeneousLocalization.Away.mk _ (X_mem_homogeneousSubmodule a) k P hP) := by
      apply (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective
      refine (complexPoint_inv_evaluate_eq_appLE _ _ p hle).trans ?_
      refine Eq.trans ?_ (key (p.left ≫ j) _ hpj' hle _)
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.comp_appLE p.left j
          (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)) ⊤ hle)) _).symm
    rw [hev, HomogeneousLocalization.Away.lift_mk]
    have hun : ((hu.unit ^ k : ℂˣ) : ℂ) = v a ^ k := by simp
    rw [← hun, mul_assoc, Units.inv_mul, mul_one]
    rfl

/-- A closed subscheme of projective space is covered by affine opens, one for each homogeneous
coordinate, whose complex points are those at which the coordinate is not zero and whose
functions are the homogeneous fractions with powers of the coordinate as denominators. -/
theorem masterTwoWeight_exists_charts {Z : Over S} {n : ℕ} (i : Z ⟶ Pr[n])
    [IsClosedImmersion i.left] :
    ∃ U : Fin (n + 1) → Z.left.affineOpens,
      (∀ x : Z.left, ∃ a, x ∈ (U a).1) ∧
      (∀ (p : ComplexPoint Z) (v : CoordinateSpace n) (hv : v ≠ 0),
        Point.map i p = vectorToComplexPoint v hv → ∀ a, p.underlying ∈ (U a).1 ↔ v a ≠ 0) ∧
      (∀ a (s : Γ(Z.left, (U a).1)), ∃ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ),
        P.IsHomogeneous k ∧ ∀ (p : ComplexPoint Z) (v : CoordinateSpace n) (hv : v ≠ 0),
          Point.map i p = vectorToComplexPoint v hv → v a ≠ 0 →
            Point.evaluate _ s p * v a ^ k = eval v P) ∧
      ∀ a (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous k →
        ∃ s : Γ(Z.left, (U a).1), ∀ (p : ComplexPoint Z) (v : CoordinateSpace n) (hv : v ≠ 0),
          Point.map i p = vectorToComplexPoint v hv → v a ≠ 0 →
            Point.evaluate _ s p * v a ^ k = eval v P := by
  let j : Z.left ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    i.left ≫ (projectiveSpaceProjIso (Fin (n + 1)) ℂ).inv
  have hj : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i.left ≫ _))
  have haff : ∀ a : Fin (n + 1),
      IsAffineOpen (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)) := fun a =>
    Proj.isAffineOpen_basicOpen _ (X a) (X_mem_homogeneousSubmodule a) one_pos
  have hmain := fun a p v hv h => masterTwoWeight_proj_evaluate i a p v hv h
  refine ⟨fun a => ⟨j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a),
    (haff a).preimage j⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (n + 1)) ℂ)
      (X : Fin (n + 1) → _) (irrelevant_eq_span_X _ _).le
    have h2 : j x ∈ ⨆ a, Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) := by
      rw [h1]; trivial
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    exact ⟨a, ha⟩
  · intro p v hv h a
    exact (hmain a p v hv h).1
  · intro a s
    obtain ⟨t, rfl⟩ := j.app_surjective _ (haff a) s
    obtain ⟨m, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway
      (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a) (X_mem_homogeneousSubmodule a)
        one_pos).hom).surjective t
    obtain ⟨k, P, hP, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
      (X_mem_homogeneousSubmodule a) m
    exact ⟨k, P, by simpa using hP, fun p v hv h ha => (hmain a p v hv h).2 ha k P hP⟩
  · intro a k P hP
    have hP' : P ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (k • 1) := by simpa using hP
    refine ⟨j.app (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a))
      ((Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X a)).hom
        (HomogeneousLocalization.Away.mk _ (X_mem_homogeneousSubmodule a) k P hP')), ?_⟩
    intro p v hv h ha
    exact (hmain a p v hv h).2 ha k P hP'

end HodgeAtoms

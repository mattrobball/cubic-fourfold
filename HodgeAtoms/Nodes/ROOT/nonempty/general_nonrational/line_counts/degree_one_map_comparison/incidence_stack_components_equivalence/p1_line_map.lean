module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import Mathlib.AlgebraicGeometry.Gluing

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- Compatibility of the two local maps on the overlap of the standard charts. -/
theorem p1GlueCompat {A : Type} [CommRing A] {Y : Scheme.{0}}
    (f0 f1 : Spec (CommRingCat.of (Polynomial A)) ⟶ Y)
    (h : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1) :
    ∀ x y : Fin 2,
      pullback.fst (if x = 0 then p1Chart0 A else p1Chart1 A)
          (if y = 0 then p1Chart0 A else p1Chart1 A) ≫
          (if x = 0 then f0 else f1) =
        pullback.snd (if x = 0 then p1Chart0 A else p1Chart1 A)
          (if y = 0 then p1Chart0 A else p1Chart1 A) ≫
          (if y = 0 then f0 else f1) := by
  haveI : IsOpenImmersion (p1Chart0 A) := (p1Charts_props A).1
  haveI : IsOpenImmersion (p1Chart1 A) := (p1Charts_props A).2.1
  intro x y
  fin_cases x <;> fin_cases y
  · change pullback.fst (p1Chart0 A) (p1Chart0 A) ≫ f0 =
        pullback.snd (p1Chart0 A) (p1Chart0 A) ≫ f0
    have hfst : pullback.fst (p1Chart0 A) (p1Chart0 A) =
        pullback.snd (p1Chart0 A) (p1Chart0 A) :=
      (cancel_mono (p1Chart0 A)).mp pullback.condition
    rw [hfst]
  · change pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
        pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1
    exact h
  · change pullback.fst (p1Chart1 A) (p1Chart0 A) ≫ f1 =
        pullback.snd (p1Chart1 A) (p1Chart0 A) ≫ f0
    let e := pullbackSymmetry (p1Chart1 A) (p1Chart0 A)
    have hl : pullback.fst (p1Chart1 A) (p1Chart0 A) =
        e.hom ≫ pullback.snd (p1Chart0 A) (p1Chart1 A) := by
      rw [← pullbackSymmetry_hom_comp_snd (f := p1Chart1 A) (g := p1Chart0 A)]
    have hs : pullback.snd (p1Chart1 A) (p1Chart0 A) =
        e.hom ≫ pullback.fst (p1Chart0 A) (p1Chart1 A) := by
      rw [← pullbackSymmetry_hom_comp_fst (f := p1Chart1 A) (g := p1Chart0 A)]
    calc
      pullback.fst (p1Chart1 A) (p1Chart0 A) ≫ f1
          = (e.hom ≫ pullback.snd (p1Chart0 A) (p1Chart1 A)) ≫ f1 := by rw [hl]
      _ = e.hom ≫ (pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1) := by
            rw [Category.assoc]
      _ = e.hom ≫ (pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0) := by
            rw [← h]
      _ = (e.hom ≫ pullback.fst (p1Chart0 A) (p1Chart1 A)) ≫ f0 := by
            rw [Category.assoc]
      _ = pullback.snd (p1Chart1 A) (p1Chart0 A) ≫ f0 := by rw [hs]
  · change pullback.fst (p1Chart1 A) (p1Chart1 A) ≫ f1 =
        pullback.snd (p1Chart1 A) (p1Chart1 A) ≫ f1
    have hfst : pullback.fst (p1Chart1 A) (p1Chart1 A) =
        pullback.snd (p1Chart1 A) (p1Chart1 A) :=
      (cancel_mono (p1Chart1 A)).mp pullback.condition
    rw [hfst]

/-- Glue two morphisms on the standard charts of the projective line. -/
noncomputable def p1Glue {A : Type} [CommRing A] {Y : Scheme.{0}}
    (f0 f1 : Spec (CommRingCat.of (Polynomial A)) ⟶ Y)
    (h : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1) : P1 A ⟶ Y :=
  (p1Cover A).glueMorphisms
    (fun i : Fin 2 => if i = 0 then f0 else f1)
    (p1GlueCompat f0 f1 h)

/-- Restriction of `p1Glue` to the chart at `0`. -/
theorem p1Glue_zero {A : Type} [CommRing A] {Y : Scheme.{0}}
    (f0 f1 : Spec (CommRingCat.of (Polynomial A)) ⟶ Y)
    (h : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1) :
    p1Chart0 A ≫ p1Glue f0 f1 h = f0 := by
  have h0 := (p1Cover A).ι_glueMorphisms
    (fun i : Fin 2 => if i = 0 then f0 else f1)
    (p1GlueCompat f0 f1 h) (0 : Fin 2)
  change p1Chart0 A ≫ (p1Cover A).glueMorphisms
    (fun i : Fin 2 => if i = 0 then f0 else f1)
    (p1GlueCompat f0 f1 h) = f0
  exact h0

/-- Restriction of `p1Glue` to the chart at `1`. -/
theorem p1Glue_one {A : Type} [CommRing A] {Y : Scheme.{0}}
    (f0 f1 : Spec (CommRingCat.of (Polynomial A)) ⟶ Y)
    (h : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1) :
    p1Chart1 A ≫ p1Glue f0 f1 h = f1 := by
  have h1 := (p1Cover A).ι_glueMorphisms
    (fun i : Fin 2 => if i = 0 then f0 else f1)
    (p1GlueCompat f0 f1 h) (1 : Fin 2)
  change p1Chart1 A ≫ (p1Cover A).glueMorphisms
    (fun i : Fin 2 => if i = 0 then f0 else f1)
    (p1GlueCompat f0 f1 h) = f1
  exact h1


/-- A map from the projective line `P1 A` to projective space over `Spec R` defined by two
families of coordinates `a` and `b` over `A`, when both local coordinate families on the
standard charts generate the unit ideal. -/
theorem lineMap_exists {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type} [Fintype ι]
    (a b : ι → A)
    (hcoord0 : Ideal.span (Set.range fun k =>
      algebraMap A (Polynomial A) (a k) + Polynomial.X * algebraMap A (Polynomial A) (b k)) = ⊤)
    (hcoord1 : Ideal.span (Set.range fun k =>
      algebraMap A (Polynomial A) (b k) + Polynomial.X * algebraMap A (Polynomial A) (a k)) = ⊤) :
    ∃ l : P1 A ⟶ ProjectiveSpace ι (Spec (CommRingCat.of R)),
      ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ l =
          projectiveCoordinatePoint (R := R)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw := by
  classical
  let B0 := Polynomial A
  let x0 : Fin 2 → B0 := ![1, Polynomial.X]
  let x1 : Fin 2 → B0 := ![Polynomial.X, 1]
  have hvx0 : Ideal.span (Set.range x0) = ⊤ := by
    have h1 : (1 : B0) ∈ Ideal.span (Set.range x0) := by
      exact Ideal.subset_span ⟨0, by simp [x0]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hvx1 : Ideal.span (Set.range x1) = ⊤ := by
    have h1 : (1 : B0) ∈ Ideal.span (Set.range x1) := by
      exact Ideal.subset_span ⟨1, by simp [x1]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  let f0coords : ι → B0 := fun k =>
    algebraMap A B0 (a k) + Polynomial.X * algebraMap A B0 (b k)
  let f1coords : ι → B0 := fun k =>
    algebraMap A B0 (b k) + Polynomial.X * algebraMap A B0 (a k)
  have hspan0 : Ideal.span (Set.range f0coords) = ⊤ := by
    simpa only [f0coords, B0] using hcoord0
  have hspan1 : Ideal.span (Set.range f1coords) = ⊤ := by
    simpa only [f1coords, B0] using hcoord1
  let f0 : Spec (CommRingCat.of B0) ⟶ ProjectiveSpace ι (Spec (CommRingCat.of R)) :=
    projectiveCoordinatePoint (R := R) f0coords hspan0
  let f1 : Spec (CommRingCat.of B0) ⟶ ProjectiveSpace ι (Spec (CommRingCat.of R)) :=
    projectiveCoordinatePoint (R := R) f1coords hspan1
  have hcompat : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1 := by
    let base0 : Spec (CommRingCat.of B0) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B0))
    let base : pullback (p1Chart0 A) (p1Chart1 A) ⟶ Spec (CommRingCat.of A) :=
      pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ base0
    have hbase0_c0 : p1Chart0 A ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = base0 := by
      rw [p1Chart0_eq]
      dsimp only [base0]
      exact projectiveCoordinatePoint_toBase (R := A)
        (![1, Polynomial.X] : Fin 2 → Polynomial A) _
    have hbase0_c1 : p1Chart1 A ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = base0 := by
      rw [p1Chart1_eq]
      dsimp only [base0]
      exact projectiveCoordinatePoint_toBase (R := A)
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) _
    have hbase_eq : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ base0 =
        pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ base0 := by
      have hcond := pullback.condition (f := p1Chart0 A) (g := p1Chart1 A)
      have h := congrArg (fun m => m ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) hcond
      simpa only [Category.assoc, hbase0_c0, hbase0_c1] using h
    refine Scheme.hom_ext_of_forall_spec_over (R := A) base ?_
    intro B _ _ test htest
    letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
    haveI : IsScalarTower R A B :=
      IsScalarTower.of_algebraMap_eq (fun c => rfl)
    let p := test ≫ pullback.fst (p1Chart0 A) (p1Chart1 A)
    let q := test ≫ pullback.snd (p1Chart0 A) (p1Chart1 A)
    obtain ⟨α, hα⟩ := Spec.map_surjective p
    obtain ⟨β, hβ⟩ := Spec.map_surjective q
    have hpbase : p ≫ base0 =
        Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
      have h := htest
      dsimp only [base, p, base0] at h ⊢
      simpa [Category.assoc] using h
    have hqbase : q ≫ base0 =
        Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
      calc
        q ≫ base0 = (test ≫ pullback.snd (p1Chart0 A) (p1Chart1 A)) ≫ base0 := rfl
        _ = test ≫ pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ base0 := by
              rw [Category.assoc]
        _ = test ≫ pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ base0 := by
              rw [← hbase_eq]
        _ = test ≫ base := by
              dsimp only [base]
        _ = Spec.map (CommRingCat.ofHom (algebraMap A B)) := htest
    have hα_base : CommRingCat.ofHom (algebraMap A B0) ≫ α =
        CommRingCat.ofHom (algebraMap A B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hα]
      change p ≫ base0 = Spec.map (CommRingCat.ofHom (algebraMap A B))
      exact hpbase
    have hβ_base : CommRingCat.ofHom (algebraMap A B0) ≫ β =
        CommRingCat.ofHom (algebraMap A B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hβ]
      change q ≫ base0 = Spec.map (CommRingCat.ofHom (algebraMap A B))
      exact hqbase
    have hαA : ∀ r : A, α.hom (algebraMap A B0 r) = algebraMap A B r := by
      intro r
      have h := ConcreteCategory.congr_hom hα_base r
      simpa using h
    have hβA : ∀ r : A, β.hom (algebraMap A B0 r) = algebraMap A B r := by
      intro r
      have h := ConcreteCategory.congr_hom hβ_base r
      simpa using h
    let t : B := α.hom Polynomial.X
    let s : B := β.hom Polynomial.X
    let αA : B0 →ₐ[A] B := { toRingHom := α.hom, commutes' := hαA }
    let βA : B0 →ₐ[A] B := { toRingHom := β.hom, commutes' := hβA }
    let αC : B0 →ₐ[R] B :=
      { toRingHom := α.hom
        commutes' := fun c => by
          have h := hαA (algebraMap R A c)
          simpa [IsScalarTower.algebraMap_apply R A B,
            IsScalarTower.algebraMap_apply R A B0] using h }
    let βC : B0 →ₐ[R] B :=
      { toRingHom := β.hom
        commutes' := fun c => by
          have h := hβA (algebraMap R A c)
          simpa [IsScalarTower.algebraMap_apply R A B,
            IsScalarTower.algebraMap_apply R A B0] using h }
    let v0 : Fin 2 → B := fun k => αA (x0 k)
    let v1 : Fin 2 → B := fun k => βA (x1 k)
    have hv0top : Ideal.span (Set.range v0) = ⊤ := by
      have h0 : v0 0 = 1 := by simp [v0, x0, αA]
      have hmem : (1 : B) ∈ Ideal.span (Set.range v0) := by
        rw [← h0]
        exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
    have hv1top : Ideal.span (Set.range v1) = ⊤ := by
      have h1 : v1 1 = 1 := by simp [v1, x1, βA]
      have hmem : (1 : B) ∈ Ideal.span (Set.range v1) := by
        rw [← h1]
        exact Ideal.subset_span ⟨1, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
    have hp_c0 : p ≫ p1Chart0 A =
        projectiveCoordinatePoint (R := A) v0 hv0top := by
      rw [← hα]
      change Spec.map (CommRingCat.ofHom αA.toRingHom) ≫ p1Chart0 A = _
      have hc0 : p1Chart0 A =
          projectiveCoordinatePoint (R := A) x0 hvx0 := by
        rw [p1Chart0_eq]
      rw [hc0]
      exact projectiveCoordinatePoint_map (R := A) αA x0 hvx0
        (ideal_span_range_algHom_eq_top αA hvx0)
    have hq_c1 : q ≫ p1Chart1 A =
        projectiveCoordinatePoint (R := A) v1 hv1top := by
      rw [← hβ]
      change Spec.map (CommRingCat.ofHom βA.toRingHom) ≫ p1Chart1 A = _
      have hc1 : p1Chart1 A =
          projectiveCoordinatePoint (R := A) x1 hvx1 := by
        rw [p1Chart1_eq]
      rw [hc1]
      exact projectiveCoordinatePoint_map (R := A) βA x1 hvx1
        (ideal_span_range_algHom_eq_top βA hvx1)
    have hcond : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ p1Chart0 A =
        pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ p1Chart1 A :=
      pullback.condition
    have hc : p ≫ p1Chart0 A = q ≫ p1Chart1 A := by
      simpa [p, q, Category.assoc] using congrArg (fun m => test ≫ m) hcond
    have hpt_eq : projectiveCoordinatePoint (R := A) v0 hv0top =
        projectiveCoordinatePoint (R := A) v1 hv1top := by
      calc
        projectiveCoordinatePoint (R := A) v0 hv0top = p ≫ p1Chart0 A :=
          hp_c0.symm
        _ = q ≫ p1Chart1 A := hc
        _ = projectiveCoordinatePoint (R := A) v1 hv1top := hq_c1
    obtain ⟨u, hu⟩ :=
      projective_coordinate_proportional (R := A) v0 v1 hv0top hv1top hpt_eq
    have hs_eq : s = (u : B) := by
      have h := hu 0
      simpa [v1, v0, x1, x0, βA, αA, s] using h
    have hut : (u : B) * t = 1 := by
      have h := hu 1
      have h' : (1 : B) = (u : B) * t := by
        simpa [v1, v0, x1, x0, βA, αA, t] using h
      exact h'.symm
    have hpt0 : p ≫ f0 = projectiveCoordinatePoint (R := R)
        (fun k => αC (f0coords k))
        (ideal_span_range_algHom_eq_top αC hspan0) := by
      rw [← hα]
      change Spec.map (CommRingCat.ofHom αC.toRingHom) ≫ f0 = _
      dsimp only [f0]
      exact projectiveCoordinatePoint_map (R := R) αC f0coords hspan0
        (ideal_span_range_algHom_eq_top αC hspan0)
    have hpt1 : q ≫ f1 = projectiveCoordinatePoint (R := R)
        (fun k => βC (f1coords k))
        (ideal_span_range_algHom_eq_top βC hspan1) := by
      rw [← hβ]
      change Spec.map (CommRingCat.ofHom βC.toRingHom) ≫ f1 = _
      dsimp only [f1]
      exact projectiveCoordinatePoint_map (R := R) βC f1coords hspan1
        (ideal_span_range_algHom_eq_top βC hspan1)
    have hA_coord : ∀ k, αC (f0coords k) =
        algebraMap A B (a k) + t * algebraMap A B (b k) := by
      intro k
      dsimp only [f0coords]
      rw [map_add, map_mul]
      have hαC : ∀ r : A, αC (algebraMap A B0 r) = algebraMap A B r := hαA
      have hαX : αC Polynomial.X = t := rfl
      rw [hαC, hαC, hαX]
    have hB_coord : ∀ k, βC (f1coords k) =
        algebraMap A B (b k) + s * algebraMap A B (a k) := by
      intro k
      dsimp only [f1coords]
      rw [map_add, map_mul]
      have hβC : ∀ r : A, βC (algebraMap A B0 r) = algebraMap A B r := hβA
      have hβX : βC Polynomial.X = s := rfl
      rw [hβC, hβC, hβX]
    have hB_eq : ∀ k, βC (f1coords k) =
        (u : B) * αC (f0coords k) := by
      intro k
      rw [hA_coord k, hB_coord k, hs_eq, mul_add, ← mul_assoc, hut, one_mul, add_comm]
    have hpt_final : projectiveCoordinatePoint (R := R)
        (fun k => αC (f0coords k))
        (ideal_span_range_algHom_eq_top αC hspan0) =
        projectiveCoordinatePoint (R := R)
          (fun k => βC (f1coords k))
          (ideal_span_range_algHom_eq_top βC hspan1) := by
      exact (projectiveCoordinatePoint_eq_of_unit_rescaling (R := R)
        (fun k => βC (f1coords k)) (fun k => αC (f0coords k)) _ _ u hB_eq).symm
    change p ≫ f0 = q ≫ f1
    rw [hpt0, hpt1]
    exact hpt_final
  let l : P1 A ⟶ ProjectiveSpace ι (Spec (CommRingCat.of R)) := p1Glue f0 f1 hcompat
  refine ⟨l, ?_⟩
  intro B _ _ _ _ v hv hw
  let w : ι → B := fun k =>
    v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)
  change projectiveCoordinatePoint (R := A) v hv ≫ l =
    projectiveCoordinatePoint (R := R) w hw
  apply Scheme.hom_ext_of_forall
  intro x
  have hnot : ¬ ∀ k : Fin 2, v k ∈ x.asIdeal := by
    intro h
    have hspan_le : Ideal.span (Set.range v) ≤ x.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact h k
    rw [hv] at hspan_le
    have htop : x.asIdeal = ⊤ := top_le_iff.mp hspan_le
    exact x.isPrime.ne_top htop
  push_neg at hnot
  obtain ⟨k, hk⟩ := hnot
  fin_cases k
  · let U : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen (v 0)
    have hxU : x ∈ U := (PrimeSpectrum.mem_basicOpen (v 0) x).mpr hk
    refine ⟨U, hxU, ?_⟩
    let B' := Localization.Away (v 0)
    let loc : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B B'))
    have hUloc : (AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of B) (v 0)).hom ≫ loc = U.ι := by
      simpa [loc, U] using AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap
        (R := CommRingCat.of B) (v 0)
    have hloc : loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l) =
        loc ≫ projectiveCoordinatePoint (R := R) w hw := by
      let v' : Fin 2 → B' := fun i => algebraMap B B' (v i)
      have hv'top : Ideal.span (Set.range v') = ⊤ := by
        simpa [v', IsScalarTower.toAlgHom_apply] using
          ideal_span_range_algHom_eq_top (R := A)
            (IsScalarTower.toAlgHom A B B') hv
      have hleft_loc : loc ≫ projectiveCoordinatePoint (R := A) v hv =
          projectiveCoordinatePoint (R := A) v' hv'top := by
        simpa [loc, v', IsScalarTower.toAlgHom_apply] using
          projectiveCoordinatePoint_map (R := A)
            (IsScalarTower.toAlgHom A B B') v hv
            (ideal_span_range_algHom_eq_top (R := A)
              (IsScalarTower.toAlgHom A B B') hv)
      let hunit : IsUnit (algebraMap B B' (v 0)) :=
        IsLocalization.Away.algebraMap_isUnit (R := B) (S := B') (v 0)
      let u : B'ˣ := hunit.unit
      have hu_val : (u : B') = algebraMap B B' (v 0) := hunit.unit_spec
      have hmul : (u : B') * ((u⁻¹ : B'ˣ) : B') = 1 := by
        simpa using Units.mul_inv u
      let t : B' := v' 1 * ((u⁻¹ : B'ˣ) : B')
      have hut : (u : B') * t = v' 1 := by
        dsimp only [t]
        calc
          (u : B') * (v' 1 * ((u⁻¹ : B'ˣ) : B'))
              = v' 1 * ((u : B') * ((u⁻¹ : B'ˣ) : B')) := by ring
          _ = v' 1 := by rw [hmul, mul_one]
      have hv'_u : ∀ i : Fin 2, v' i = (u : B') *
          (if i = 0 then 1 else t) := by
        intro i
        fin_cases i
        · have h0 : v' 0 = (u : B') := hu_val.symm
          simpa using h0
        · simpa using hut.symm
      let φ0 : Polynomial A →ₐ[A] B' := Polynomial.aeval t
      have hφ0_X : φ0 Polynomial.X = t := by
        dsimp only [φ0]
        exact Polynomial.aeval_X t
      have hφ0_span : Ideal.span (Set.range fun i : Fin 2 => φ0 (x0 i)) = ⊤ :=
        ideal_span_range_algHom_eq_top (R := A) φ0 hvx0
      have hv'_eq_chart : projectiveCoordinatePoint (R := A) v' hv'top =
          Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ p1Chart0 A := by
        have hres : projectiveCoordinatePoint (R := A) v' hv'top =
            projectiveCoordinatePoint (R := A)
              (fun i => φ0 (x0 i)) hφ0_span := by
          refine projectiveCoordinatePoint_eq_of_unit_rescaling (R := A)
            v' (fun i => φ0 (x0 i)) hv'top hφ0_span u ?_
          intro i
          rw [hv'_u i]
          congr 1
          have hx0_i : x0 i = if i = 0 then 1 else Polynomial.X := by
            dsimp only [x0]
            fin_cases i <;> simp
          rw [hx0_i]
          by_cases hi : i = 0
          · simp [hi, φ0]
          · simp [hi, hφ0_X]
        rw [hres]
        have hc0 : p1Chart0 A =
            projectiveCoordinatePoint (R := A) x0 hvx0 := by
          rw [p1Chart0_eq]
        rw [hc0]
        exact (projectiveCoordinatePoint_map (R := A) φ0 x0 hvx0 hφ0_span).symm
      have hleft_pt : loc ≫ projectiveCoordinatePoint (R := A) v hv =
          Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ p1Chart0 A :=
        hleft_loc.trans hv'_eq_chart
      have hl0 : p1Chart0 A ≫ l = f0 := by
        dsimp only [l]
        exact p1Glue_zero f0 f1 hcompat
      have hleft_l : loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l) =
          Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ f0 := by
        calc
          loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l)
              = (loc ≫ projectiveCoordinatePoint (R := A) v hv) ≫ l := by
                    rw [← Category.assoc]
          _ = (Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ p1Chart0 A) ≫ l := by
                    rw [hleft_pt]
          _ = Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ (p1Chart0 A ≫ l) := by
                    rw [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ f0 := by rw [hl0]
      let φ0C : Polynomial A →ₐ[R] B' :=
        { toRingHom := φ0.toRingHom
          commutes' := fun c => by
            have h := φ0.commutes (algebraMap R A c)
            simpa [IsScalarTower.algebraMap_apply R A (Polynomial A),
              IsScalarTower.algebraMap_apply R A B'] using h }
      have hspan_phi0 : Ideal.span (Set.range fun k => φ0C (f0coords k)) = ⊤ :=
        ideal_span_range_algHom_eq_top (R := R) φ0C hspan0
      have hloc_f0 : Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ f0 =
          projectiveCoordinatePoint (R := R)
            (fun k => φ0C (f0coords k)) hspan_phi0 := by
        change Spec.map (CommRingCat.ofHom φ0C.toRingHom) ≫ f0 = _
        dsimp only [f0]
        exact projectiveCoordinatePoint_map (R := R) φ0C f0coords hspan0 hspan_phi0
      have hφ0C_A : ∀ r : A, φ0C (algebraMap A B0 r) = algebraMap A B' r := by
        intro r
        change φ0 (algebraMap A B0 r) = algebraMap A B' r
        simpa [B0] using φ0.commutes r
      have hφ0C_X : φ0C Polynomial.X = t := by
        change φ0 Polynomial.X = t
        exact hφ0_X
      have hφ0C_coord : ∀ k, φ0C (f0coords k) =
          algebraMap A B' (a k) + t * algebraMap A B' (b k) := by
        intro k
        dsimp only [f0coords]
        rw [map_add, map_mul, hφ0C_A, hφ0C_A, hφ0C_X]
      have hcompA : ∀ r : A, algebraMap B B' (algebraMap A B r) =
          algebraMap A B' r := fun r =>
        (IsScalarTower.algebraMap_apply A B B' r).symm
      have hspan_local_w : Ideal.span (Set.range fun k => algebraMap B B' (w k)) = ⊤ := by
        simpa [w, IsScalarTower.toAlgHom_apply] using
          ideal_span_range_algHom_eq_top (R := R)
            (IsScalarTower.toAlgHom R B B') hw
      have hloc_w_val : ∀ k, algebraMap B B' (w k) =
          (u : B') * φ0C (f0coords k) := by
        intro k
        dsimp only [w]
        rw [map_add, map_mul, map_mul, hcompA, hcompA, hφ0C_coord k]
        have hv0u : algebraMap B B' (v 0) = (u : B') := hu_val.symm
        have hv1u : algebraMap B B' (v 1) = v' 1 := rfl
        rw [hv0u, hv1u, ← hut, mul_add]
        ring
      have hloc_w_pt : loc ≫ projectiveCoordinatePoint (R := R) w hw =
          projectiveCoordinatePoint (R := R)
            (fun k => algebraMap B B' (w k)) hspan_local_w := by
        simpa [loc, IsScalarTower.toAlgHom_apply] using
          projectiveCoordinatePoint_map (R := R)
            (IsScalarTower.toAlgHom R B B') w hw
            (ideal_span_range_algHom_eq_top (R := R)
              (IsScalarTower.toAlgHom R B B') hw)
      have hpt_w_eq : projectiveCoordinatePoint (R := R)
            (fun k => algebraMap B B' (w k)) hspan_local_w =
          projectiveCoordinatePoint (R := R)
            (fun k => φ0C (f0coords k)) hspan_phi0 := by
        exact projectiveCoordinatePoint_eq_of_unit_rescaling (R := R)
          (fun k => algebraMap B B' (w k)) (fun k => φ0C (f0coords k))
          hspan_local_w hspan_phi0 u hloc_w_val
      calc
        loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l)
            = Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ f0 := hleft_l
        _ = projectiveCoordinatePoint (R := R)
              (fun k => φ0C (f0coords k)) hspan_phi0 := hloc_f0
        _ = projectiveCoordinatePoint (R := R)
              (fun k => algebraMap B B' (w k)) hspan_local_w := hpt_w_eq.symm
        _ = loc ≫ projectiveCoordinatePoint (R := R) w hw := hloc_w_pt.symm
    rw [← hUloc]
    simp only [Category.assoc]
    rw [hloc]
  · let U : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen (v 1)
    have hxU : x ∈ U := (PrimeSpectrum.mem_basicOpen (v 1) x).mpr hk
    refine ⟨U, hxU, ?_⟩
    let B' := Localization.Away (v 1)
    let loc : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B B'))
    have hUloc : (AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of B) (v 1)).hom ≫ loc = U.ι := by
      simpa [loc, U] using AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap
        (R := CommRingCat.of B) (v 1)
    have hloc : loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l) =
        loc ≫ projectiveCoordinatePoint (R := R) w hw := by
      let v' : Fin 2 → B' := fun i => algebraMap B B' (v i)
      have hv'top : Ideal.span (Set.range v') = ⊤ := by
        simpa [v', IsScalarTower.toAlgHom_apply] using
          ideal_span_range_algHom_eq_top (R := A)
            (IsScalarTower.toAlgHom A B B') hv
      have hleft_loc : loc ≫ projectiveCoordinatePoint (R := A) v hv =
          projectiveCoordinatePoint (R := A) v' hv'top := by
        simpa [loc, v', IsScalarTower.toAlgHom_apply] using
          projectiveCoordinatePoint_map (R := A)
            (IsScalarTower.toAlgHom A B B') v hv
            (ideal_span_range_algHom_eq_top (R := A)
              (IsScalarTower.toAlgHom A B B') hv)
      let hunit : IsUnit (algebraMap B B' (v 1)) :=
        IsLocalization.Away.algebraMap_isUnit (R := B) (S := B') (v 1)
      let u : B'ˣ := hunit.unit
      have hu_val : (u : B') = algebraMap B B' (v 1) := hunit.unit_spec
      have hmul : (u : B') * ((u⁻¹ : B'ˣ) : B') = 1 := by
        simpa using Units.mul_inv u
      let t : B' := v' 0 * ((u⁻¹ : B'ˣ) : B')
      have hut : (u : B') * t = v' 0 := by
        dsimp only [t]
        calc
          (u : B') * (v' 0 * ((u⁻¹ : B'ˣ) : B'))
              = v' 0 * ((u : B') * ((u⁻¹ : B'ˣ) : B')) := by ring
          _ = v' 0 := by rw [hmul, mul_one]
      have hv'_u : ∀ i : Fin 2, v' i = (u : B') *
          (if i = 1 then 1 else t) := by
        intro i
        fin_cases i
        · simpa using hut.symm
        · have h1 : v' 1 = (u : B') := hu_val.symm
          simpa using h1
      let φ1 : Polynomial A →ₐ[A] B' := Polynomial.aeval t
      have hφ1_X : φ1 Polynomial.X = t := by
        dsimp only [φ1]
        exact Polynomial.aeval_X t
      have hφ1_span : Ideal.span (Set.range fun i : Fin 2 => φ1 (x1 i)) = ⊤ :=
        ideal_span_range_algHom_eq_top (R := A) φ1 hvx1
      have hv'_eq_chart : projectiveCoordinatePoint (R := A) v' hv'top =
          Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ p1Chart1 A := by
        have hres : projectiveCoordinatePoint (R := A) v' hv'top =
            projectiveCoordinatePoint (R := A)
              (fun i => φ1 (x1 i)) hφ1_span := by
          refine projectiveCoordinatePoint_eq_of_unit_rescaling (R := A)
            v' (fun i => φ1 (x1 i)) hv'top hφ1_span u ?_
          intro i
          rw [hv'_u i]
          congr 1
          have hx1_i : x1 i = if i = 1 then 1 else Polynomial.X := by
            dsimp only [x1]
            fin_cases i <;> simp
          rw [hx1_i]
          by_cases hi : i = 1
          · simp [hi, φ1]
          · simp [hi, hφ1_X]
        rw [hres]
        have hc1 : p1Chart1 A =
            projectiveCoordinatePoint (R := A) x1 hvx1 := by
          rw [p1Chart1_eq]
        rw [hc1]
        exact (projectiveCoordinatePoint_map (R := A) φ1 x1 hvx1 hφ1_span).symm
      have hleft_pt : loc ≫ projectiveCoordinatePoint (R := A) v hv =
          Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ p1Chart1 A :=
        hleft_loc.trans hv'_eq_chart
      have hl1 : p1Chart1 A ≫ l = f1 := by
        dsimp only [l]
        exact p1Glue_one f0 f1 hcompat
      have hleft_l : loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l) =
          Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ f1 := by
        calc
          loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l)
              = (loc ≫ projectiveCoordinatePoint (R := A) v hv) ≫ l := by
                    rw [← Category.assoc]
          _ = (Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ p1Chart1 A) ≫ l := by
                    rw [hleft_pt]
          _ = Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ (p1Chart1 A ≫ l) := by
                    rw [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ f1 := by rw [hl1]
      let φ1C : Polynomial A →ₐ[R] B' :=
        { toRingHom := φ1.toRingHom
          commutes' := fun c => by
            have h := φ1.commutes (algebraMap R A c)
            simpa [IsScalarTower.algebraMap_apply R A (Polynomial A),
              IsScalarTower.algebraMap_apply R A B'] using h }
      have hspan_phi1 : Ideal.span (Set.range fun k => φ1C (f1coords k)) = ⊤ :=
        ideal_span_range_algHom_eq_top (R := R) φ1C hspan1
      have hloc_f1 : Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ f1 =
          projectiveCoordinatePoint (R := R)
            (fun k => φ1C (f1coords k)) hspan_phi1 := by
        change Spec.map (CommRingCat.ofHom φ1C.toRingHom) ≫ f1 = _
        dsimp only [f1]
        exact projectiveCoordinatePoint_map (R := R) φ1C f1coords hspan1 hspan_phi1
      have hφ1C_A : ∀ r : A, φ1C (algebraMap A B0 r) = algebraMap A B' r := by
        intro r
        change φ1 (algebraMap A B0 r) = algebraMap A B' r
        simpa [B0] using φ1.commutes r
      have hφ1C_X : φ1C Polynomial.X = t := by
        change φ1 Polynomial.X = t
        exact hφ1_X
      have hφ1C_coord : ∀ k, φ1C (f1coords k) =
          algebraMap A B' (b k) + t * algebraMap A B' (a k) := by
        intro k
        dsimp only [f1coords]
        rw [map_add, map_mul, hφ1C_A, hφ1C_A, hφ1C_X]
      have hcompA : ∀ r : A, algebraMap B B' (algebraMap A B r) =
          algebraMap A B' r := fun r =>
        (IsScalarTower.algebraMap_apply A B B' r).symm
      have hspan_local_w : Ideal.span (Set.range fun k => algebraMap B B' (w k)) = ⊤ := by
        simpa [w, IsScalarTower.toAlgHom_apply] using
          ideal_span_range_algHom_eq_top (R := R)
            (IsScalarTower.toAlgHom R B B') hw
      have hloc_w_val : ∀ k, algebraMap B B' (w k) =
          (u : B') * φ1C (f1coords k) := by
        intro k
        dsimp only [w]
        rw [map_add, map_mul, map_mul, hcompA, hcompA, hφ1C_coord k]
        have hv0u : algebraMap B B' (v 0) = v' 0 := rfl
        have hv1u : algebraMap B B' (v 1) = (u : B') := hu_val.symm
        rw [hv0u, hv1u, ← hut, mul_add]
        ring
      have hloc_w_pt : loc ≫ projectiveCoordinatePoint (R := R) w hw =
          projectiveCoordinatePoint (R := R)
            (fun k => algebraMap B B' (w k)) hspan_local_w := by
        simpa [loc, IsScalarTower.toAlgHom_apply] using
          projectiveCoordinatePoint_map (R := R)
            (IsScalarTower.toAlgHom R B B') w hw
            (ideal_span_range_algHom_eq_top (R := R)
              (IsScalarTower.toAlgHom R B B') hw)
      have hpt_w_eq : projectiveCoordinatePoint (R := R)
            (fun k => algebraMap B B' (w k)) hspan_local_w =
          projectiveCoordinatePoint (R := R)
            (fun k => φ1C (f1coords k)) hspan_phi1 := by
        exact projectiveCoordinatePoint_eq_of_unit_rescaling (R := R)
          (fun k => algebraMap B B' (w k)) (fun k => φ1C (f1coords k))
          hspan_local_w hspan_phi1 u hloc_w_val
      calc
        loc ≫ (projectiveCoordinatePoint (R := A) v hv ≫ l)
            = Spec.map (CommRingCat.ofHom φ1.toRingHom) ≫ f1 := hleft_l
        _ = projectiveCoordinatePoint (R := R)
              (fun k => φ1C (f1coords k)) hspan_phi1 := hloc_f1
        _ = projectiveCoordinatePoint (R := R)
              (fun k => algebraMap B B' (w k)) hspan_local_w := hpt_w_eq.symm
        _ = loc ≫ projectiveCoordinatePoint (R := R) w hw := hloc_w_pt.symm
    rw [← hUloc]
    simp only [Category.assoc]
    rw [hloc]


/-- Existence of the joining-line morphism from `P1 A` to `P5` through two given vectors `a`
and `b` with the stated normalization. -/
theorem line_exists {A : Type} [CommRing A] [Algebra ℂ A]
    (a b : Fin 6 → A) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1) :
    ∃ l : P1 A ⟶ P5,
      ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ l =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw := by
  classical
  have h0 : Ideal.span (Set.range fun k =>
      algebraMap A (Polynomial A) (a k) +
        Polynomial.X * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have hi : (fun k => algebraMap A (Polynomial A) (a k) +
        Polynomial.X * algebraMap A (Polynomial A) (b k)) i = 1 := by
      simp [Polynomial.algebraMap_eq, hai, hbi]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        algebraMap A (Polynomial A) (a k) +
          Polynomial.X * algebraMap A (Polynomial A) (b k)) := by
      rw [← hi]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have h1 : Ideal.span (Set.range fun k =>
      algebraMap A (Polynomial A) (b k) +
        Polynomial.X * algebraMap A (Polynomial A) (a k)) = ⊤ := by
    have hj : (fun k => algebraMap A (Polynomial A) (b k) +
        Polynomial.X * algebraMap A (Polynomial A) (a k)) j = 1 := by
      simp [Polynomial.algebraMap_eq, haj, hbj]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        algebraMap A (Polynomial A) (b k) +
          Polynomial.X * algebraMap A (Polynomial A) (a k)) := by
      rw [← hj]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  exact lineMap_exists (R := ℂ) (A := A) (ι := Fin 6) a b h0 h1

/-- Uniqueness of the joining-line morphism. -/
theorem line_unique {A : Type} [CommRing A] [Algebra ℂ A]
    (a b : Fin 6 → A) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1)
    {l l' : P1 A ⟶ P5}
    (hl : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw)
    (hl' : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l' =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw) :
    l = l' := by
  classical
  let v0 : Fin 2 → Polynomial A := ![1, Polynomial.X]
  have hv0 : Ideal.span (Set.range v0) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range v0) :=
      Ideal.subset_span ⟨0, by simp [v0]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hw0 : Ideal.span (Set.range fun k =>
      v0 0 * algebraMap A (Polynomial A) (a k) +
        v0 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have hi : (fun k => v0 0 * algebraMap A (Polynomial A) (a k) +
        v0 1 * algebraMap A (Polynomial A) (b k)) i = 1 := by
      simp [v0, Polynomial.algebraMap_eq, hai, hbi]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        v0 0 * algebraMap A (Polynomial A) (a k) +
          v0 1 * algebraMap A (Polynomial A) (b k)) := by
      rw [← hi]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  let v1 : Fin 2 → Polynomial A := ![Polynomial.X, 1]
  have hv1 : Ideal.span (Set.range v1) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range v1) :=
      Ideal.subset_span ⟨1, by simp [v1]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hw1 : Ideal.span (Set.range fun k =>
      v1 0 * algebraMap A (Polynomial A) (a k) +
        v1 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have hj : (fun k => v1 0 * algebraMap A (Polynomial A) (a k) +
        v1 1 * algebraMap A (Polynomial A) (b k)) j = 1 := by
      simp [v1, Polynomial.algebraMap_eq, haj, hbj]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        v1 0 * algebraMap A (Polynomial A) (a k) +
          v1 1 * algebraMap A (Polynomial A) (b k)) := by
      rw [← hj]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  refine p1_hom_ext l l' ?_ ?_
  · have hc0 : p1Chart0 A =
        projectiveCoordinatePoint (R := A) v0 hv0 := by
        rw [p1Chart0_eq]
    rw [hc0, hl (Polynomial A) v0 hv0 hw0, hl' (Polynomial A) v0 hv0 hw0]
  · have hc1 : p1Chart1 A =
        projectiveCoordinatePoint (R := A) v1 hv1 := by
        rw [p1Chart1_eq]
    rw [hc1, hl (Polynomial A) v1 hv1 hw1, hl' (Polynomial A) v1 hv1 hw1]

/-- The joining-line morphism is a morphism over `Spec ℂ`. -/
theorem line_toBase {A : Type} [CommRing A] [Algebra ℂ A]
    (a b : Fin 6 → A) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1)
    (l : P1 A ⟶ P5)
    (hl : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw) :
    l ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
  classical
  let v0 : Fin 2 → Polynomial A := ![1, Polynomial.X]
  have hv0 : Ideal.span (Set.range v0) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range v0) :=
      Ideal.subset_span ⟨0, by simp [v0]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hw0 : Ideal.span (Set.range fun k =>
      v0 0 * algebraMap A (Polynomial A) (a k) +
        v0 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have hi : (fun k => v0 0 * algebraMap A (Polynomial A) (a k) +
        v0 1 * algebraMap A (Polynomial A) (b k)) i = 1 := by
      simp [v0, Polynomial.algebraMap_eq, hai, hbi]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        v0 0 * algebraMap A (Polynomial A) (a k) +
          v0 1 * algebraMap A (Polynomial A) (b k)) := by
      rw [← hi]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  let v1 : Fin 2 → Polynomial A := ![Polynomial.X, 1]
  have hv1 : Ideal.span (Set.range v1) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range v1) :=
      Ideal.subset_span ⟨1, by simp [v1]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hw1 : Ideal.span (Set.range fun k =>
      v1 0 * algebraMap A (Polynomial A) (a k) +
        v1 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have hj : (fun k => v1 0 * algebraMap A (Polynomial A) (a k) +
        v1 1 * algebraMap A (Polynomial A) (b k)) j = 1 := by
      simp [v1, Polynomial.algebraMap_eq, haj, hbj]
    have hmem : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        v1 0 * algebraMap A (Polynomial A) (a k) +
          v1 1 * algebraMap A (Polynomial A) (b k)) := by
      rw [← hj]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  refine p1_hom_ext
    (l ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) ?_ ?_
  · have hc0 : p1Chart0 A =
        projectiveCoordinatePoint (R := A) v0 hv0 := by
        rw [p1Chart0_eq]
    have hL : p1Chart0 A ≫ (l ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
      rw [← Category.assoc, hc0]
      rw [hl (Polynomial A) v0 hv0 hw0]
      exact projectiveCoordinatePoint_toBase (R := ℂ) _ hw0
    have hc0_base : p1Chart0 A ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
      rw [p1Chart0_eq]
      exact projectiveCoordinatePoint_toBase (R := A)
        (![1, Polynomial.X] : Fin 2 → Polynomial A) _
    have hR : p1Chart0 A ≫
        (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
      rw [← Category.assoc, hc0_base, ← Spec.map_comp]
      congr 1
    rw [hL, hR]
  · have hc1 : p1Chart1 A =
        projectiveCoordinatePoint (R := A) v1 hv1 := by
        rw [p1Chart1_eq]
    have hL : p1Chart1 A ≫ (l ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
      rw [← Category.assoc, hc1]
      rw [hl (Polynomial A) v1 hv1 hw1]
      exact projectiveCoordinatePoint_toBase (R := ℂ) _ hw1
    have hc1_base : p1Chart1 A ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
      rw [p1Chart1_eq]
      exact projectiveCoordinatePoint_toBase (R := A)
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) _
    have hR : p1Chart1 A ≫
        (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
      rw [← Category.assoc, hc1_base, ← Spec.map_comp]
      congr 1
    rw [hL, hR]

/-- A morphism into `P1 A` is determined by its base and its composite with the joining-line
morphism. -/
theorem line_cancel {A : Type} [CommRing A] [Algebra ℂ A]
    (a b : Fin 6 → A) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1)
    (l : P1 A ⟶ P5)
    (hl : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw)
    {Z : Scheme.{0}} (p q : Z ⟶ P1 A)
    (hbase : p ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      q ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
    (hline : p ≫ l = q ≫ l) : p = q := by
  classical
  let base : Z ⟶ Spec (CommRingCat.of A) :=
    p ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))
  refine Scheme.hom_ext_of_forall_spec_over (R := A) base ?_
  intro B _ _ test htest
  letI : Algebra ℂ B := ((algebraMap A B).comp (algebraMap ℂ A)).toAlgebra
  haveI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  let f := test ≫ p
  let g := test ≫ q
  have hf_base : f ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    have h := htest
    dsimp only [base, f] at h ⊢
    simpa [Category.assoc] using h
  have hg_base : g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    calc
      g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))
          = test ≫ (q ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
              dsimp only [g]
              rw [Category.assoc]
      _ = test ≫ (p ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
              rw [← hbase]
      _ = test ≫ base := by rfl
      _ = Spec.map (CommRingCat.ofHom (algebraMap A B)) := htest
  have hfg_l : f ≫ l = g ≫ l := by
    have h := congrArg (fun m => test ≫ m) hline
    simpa [f, g, Category.assoc] using h
  obtain ⟨s, hs_top, hs_prop⟩ := projective_local_coordinates (R := A) f hf_base
  apply Scheme.hom_ext_of_forall
  intro x
  have hnot_s : ∃ r ∈ s, r ∉ x.asIdeal := by
    by_contra hno
    have hall : ∀ r ∈ s, r ∈ x.asIdeal := by
      intro r hr
      by_contra hrn
      exact hno ⟨r, hr, hrn⟩
    have hspan_le : Ideal.span s ≤ x.asIdeal := Ideal.span_le.mpr hall
    rw [hs_top] at hspan_le
    exact x.isPrime.ne_top (top_le_iff.mp hspan_le)
  obtain ⟨r, hrs, hrx⟩ := hnot_s
  let U : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen r
  have hxU : x ∈ U := (PrimeSpectrum.mem_basicOpen r x).mpr hrx
  refine ⟨U, hxU, ?_⟩
  let C := Localization.Away r
  let locB : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B C))
  have hUloc : (AlgebraicGeometry.basicOpenIsoSpecAway
      (R := CommRingCat.of B) r).hom ≫ locB = U.ι := by
    simpa [locB, U] using AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap
      (R := CommRingCat.of B) r
  have hlocB_eq : locB ≫ f = locB ≫ g := by
    have hgC_base : (locB ≫ g) ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
      rw [Category.assoc, hg_base]
      dsimp only [locB]
      rw [← Spec.map_comp]
      congr 1
    obtain ⟨wset, hw_top, hw_prop⟩ :=
      projective_local_coordinates (R := A) (locB ≫ g) hgC_base
    apply Scheme.hom_ext_of_forall
    intro y
    have hnot_w : ∃ w ∈ wset, w ∉ y.asIdeal := by
      by_contra hno
      have hall : ∀ w ∈ wset, w ∈ y.asIdeal := by
        intro w hw
        by_contra hwn
        exact hno ⟨w, hw, hwn⟩
      have hspan_le : Ideal.span wset ≤ y.asIdeal := Ideal.span_le.mpr hall
      rw [hw_top] at hspan_le
      exact y.isPrime.ne_top (top_le_iff.mp hspan_le)
    obtain ⟨w, hw_mem, hwy⟩ := hnot_w
    let V : (Spec (CommRingCat.of C)).Opens := PrimeSpectrum.basicOpen w
    have hyV : y ∈ V := (PrimeSpectrum.mem_basicOpen w y).mpr hwy
    refine ⟨V, hyV, ?_⟩
    let D := Localization.Away w
    let locC : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of C) :=
      Spec.map (CommRingCat.ofHom (algebraMap C D))
    have hVloc : (AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of C) w).hom ≫ locC = V.ι := by
      simpa [locC, V] using AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap
        (R := CommRingCat.of C) w
    obtain ⟨v, hv, hfv⟩ := hs_prop ⟨r, hrs⟩
    have hfC_pt : locB ≫ f =
        projectiveCoordinatePoint (R := A) v hv := by
      simpa [locB, C] using hfv
    obtain ⟨u, hu, hgu⟩ := hw_prop ⟨w, hw_mem⟩
    have hgD_pt : locC ≫ (locB ≫ g) =
        projectiveCoordinatePoint (R := A) u hu := by
      simpa [locC, D] using hgu
    let vD : Fin 2 → D := fun k => algebraMap C D (v k)
    have hvD : Ideal.span (Set.range vD) = ⊤ := by
      simpa [vD, IsScalarTower.toAlgHom_apply] using
        ideal_span_range_algHom_eq_top (R := A)
          (IsScalarTower.toAlgHom A C D) hv
    have hfD_pt : locC ≫ (locB ≫ f) =
        projectiveCoordinatePoint (R := A) vD hvD := by
      rw [show locB ≫ f = projectiveCoordinatePoint (R := A) v hv from hfC_pt]
      have hmap := projectiveCoordinatePoint_map (R := A)
        (IsScalarTower.toAlgHom A C D) v hv
        (ideal_span_range_algHom_eq_top (R := A)
          (IsScalarTower.toAlgHom A C D) hv)
      simpa [locC, vD, IsScalarTower.toAlgHom_apply] using hmap
    have hvu_l : projectiveCoordinatePoint (R := A) vD hvD ≫ l =
        projectiveCoordinatePoint (R := A) u hu ≫ l := by
      calc
        projectiveCoordinatePoint (R := A) vD hvD ≫ l
            = (locC ≫ (locB ≫ f)) ≫ l := by rw [hfD_pt]
        _ = locC ≫ (locB ≫ (f ≫ l)) := by simp only [Category.assoc]
        _ = locC ≫ (locB ≫ (g ≫ l)) := by rw [hfg_l]
        _ = (locC ≫ (locB ≫ g)) ≫ l := by simp only [Category.assoc]
        _ = projectiveCoordinatePoint (R := A) u hu ≫ l := by rw [hgD_pt]
    let wV : Fin 6 → D := fun k =>
      vD 0 * algebraMap A D (a k) + vD 1 * algebraMap A D (b k)
    have hwV : Ideal.span (Set.range wV) = ⊤ := by
      apply top_le_iff.mp
      rw [← hvD]
      apply Ideal.span_mono
      rintro z ⟨m, rfl⟩
      fin_cases m
      · have hwi : wV i = vD 0 := by
          simp [wV, hai, hbi]
        change vD 0 ∈ Set.range wV
        exact ⟨i, hwi⟩
      · have hwj : wV j = vD 1 := by
          simp [wV, haj, hbj]
        change vD 1 ∈ Set.range wV
        exact ⟨j, hwj⟩
    let wU : Fin 6 → D := fun k =>
      u 0 * algebraMap A D (a k) + u 1 * algebraMap A D (b k)
    have hwU : Ideal.span (Set.range wU) = ⊤ := by
      apply top_le_iff.mp
      rw [← hu]
      apply Ideal.span_mono
      rintro z ⟨m, rfl⟩
      fin_cases m
      · have hwi : wU i = u 0 := by
          simp [wU, hai, hbi]
        change u 0 ∈ Set.range wU
        exact ⟨i, hwi⟩
      · have hwj : wU j = u 1 := by
          simp [wU, haj, hbj]
        change u 1 ∈ Set.range wU
        exact ⟨j, hwj⟩
    have hpt_eq : projectiveCoordinatePoint (R := ℂ) wV hwV =
        projectiveCoordinatePoint (R := ℂ) wU hwU := by
      rw [← hl D vD hvD hwV, ← hl D u hu hwU]
      exact hvu_l
    obtain ⟨c, hc⟩ := projective_coordinate_proportional (R := ℂ)
      wV wU hwV hwU hpt_eq
    have hwiV : wV i = vD 0 := by simp [wV, hai, hbi]
    have hwiU : wU i = u 0 := by simp [wU, hai, hbi]
    have hwjV : wV j = vD 1 := by simp [wV, haj, hbj]
    have hwjU : wU j = u 1 := by simp [wU, haj, hbj]
    have hu_scale : ∀ k : Fin 2, u k = (c : D) * vD k := by
      intro k
      fin_cases k
      · have hci := hc i
        simpa [hwiU, hwiV] using hci
      · have hcj := hc j
        simpa [hwjU, hwjV] using hcj
    have hpt_uv : projectiveCoordinatePoint (R := A) u hu =
        projectiveCoordinatePoint (R := A) vD hvD :=
      projectiveCoordinatePoint_eq_of_unit_rescaling (R := A) u vD hu hvD c hu_scale
    have hloc_eq : locC ≫ (locB ≫ f) = locC ≫ (locB ≫ g) := by
      calc
        locC ≫ (locB ≫ f)
            = projectiveCoordinatePoint (R := A) vD hvD := hfD_pt
        _ = projectiveCoordinatePoint (R := A) u hu := hpt_uv.symm
        _ = locC ≫ (locB ≫ g) := hgD_pt.symm
    rw [← hVloc]
    simp only [Category.assoc]
    rw [hloc_eq]
  rw [← hUloc]
  simp only [Category.assoc]
  rw [hlocB_eq]

end HodgeAtoms

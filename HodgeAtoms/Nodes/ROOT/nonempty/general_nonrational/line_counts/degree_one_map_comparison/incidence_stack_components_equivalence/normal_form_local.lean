module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import Mathlib.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The `A`-algebra and `ℂ`-algebra structures on sections of a scheme over `Spec A` form a
scalar tower. -/
theorem sectionsAlgebra_isScalarTower
    {A : Type} [CommRing A] [Algebra ℂ A] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of A)) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    letI := (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra U
    IsScalarTower ℂ A Γ(X, U) := by
  letI := π.sectionsAlgebra U
  letI := (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra U
  refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
  have hspec : Spec.map (CommRingCat.ofHom ((algebraMap A Γ(X, U)).comp (algebraMap ℂ A))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X, U))) := by
    calc
      Spec.map (CommRingCat.ofHom ((algebraMap A Γ(X, U)).comp (algebraMap ℂ A)))
          = Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
            have hfg : CommRingCat.ofHom (algebraMap ℂ A) ≫
                CommRingCat.ofHom (algebraMap A Γ(X, U)) =
                CommRingCat.ofHom ((algebraMap A Γ(X, U)).comp (algebraMap ℂ A)) := rfl
            rw [← hfg, Spec.map_comp]
      _ = (hU.fromSpec ≫ π) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
            rw [Scheme.Hom.fromSpec_toSpec (π := π) hU]
      _ = hU.fromSpec ≫ (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
            rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X, U))) := by
            exact Scheme.Hom.fromSpec_toSpec
              (π := π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) hU
  have hcat : CommRingCat.ofHom ((algebraMap A Γ(X, U)).comp (algebraMap ℂ A)) =
      CommRingCat.ofHom (algebraMap ℂ Γ(X, U)) := Spec.map_injective hspec
  have hrh : ((algebraMap A Γ(X, U)).comp (algebraMap ℂ A)) =
      algebraMap ℂ Γ(X, U) := by
    have := congrArg CommRingCat.Hom.hom hcat
    simpa using this
  exact (RingHom.congr_fun hrh c).symm


/-- Two projective coordinate points which agree and have coordinate `s` equal to `1` have the
same coordinates. -/
theorem projectiveCoordinatePoint_eq_of_eq_at
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι]
    (x y : ι → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (s : ι) (hxs : x s = 1) (hys : y s = 1)
    (hpt : projectiveCoordinatePoint (R := R) x hx =
      projectiveCoordinatePoint (R := R) y hy) :
    x = y := by
  obtain ⟨u, hu⟩ := projective_coordinate_proportional (R := R) x y hx hy hpt
  have hu1 : (u : A) = 1 := by
    have h := hu s
    rw [hxs, hys, mul_one] at h
    exact h.symm
  funext k
  rw [hu k, hu1, one_mul]

/-- The two coordinates of the projective line used on the chart at `r`. -/
def p1ChartCoords {B : Type} [CommRing B] (z : Fin 6 → B) (i j : Fin 6) (r : Fin 2) :
    Fin 2 → B :=
  if r = 0 then ![1, z j] else ![z i, 1]

/-- The coordinate family of `p1ChartCoords` generates the unit ideal. -/
theorem p1ChartCoords_span_top {B : Type} [CommRing B]
    (z : Fin 6 → B) (i j : Fin 6) (r : Fin 2) :
    Ideal.span (Set.range (p1ChartCoords z i j r)) = ⊤ := by
  fin_cases r
  · simp only [p1ChartCoords, if_pos rfl]
    have h1 : (1 : B) ∈ Ideal.span (Set.range (![1, z j] : Fin 2 → B)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [p1ChartCoords, if_neg h10]
    have h1 : (1 : B) ∈ Ideal.span (Set.range (![z i, 1] : Fin 2 → B)) :=
      Ideal.subset_span ⟨1, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one

/-- The coordinate of `P^5` used to normalize a chart piece. -/
def normalFormChartCoord (i j : Fin 6) (r : Fin 2) : Fin 6 :=
  if r = 0 then i else j

/-- Existence of normalized coordinates on a chart piece. -/
theorem normalizedChartExists
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.Opens) (hVaff : IsAffineOpen V) (s : Fin 6)
    (hVs : V ≤ curveChartOpen f s) :
    letI : Algebra ℂ Γ(C, V) :=
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V
    ∃ z : Fin 6 → Γ(C, V), z s = 1 ∧
      ∃ hz : Ideal.span (Set.range z) = ⊤,
        hVaff.fromSpec ≫ f = projectiveCoordinatePoint (R := ℂ) z hz := by
  classical
  letI : Algebra ℂ Γ(C, V) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V
  let pV : Spec (C.presheaf.obj (Opposite.op V)) ⟶ P5 := hVaff.fromSpec ≫ f
  have hpV : pV ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(C, V))) := by
    calc
      pV ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
          = hVaff.fromSpec ≫
              (f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
                dsimp only [pV]
                rw [Category.assoc]
      _ = hVaff.fromSpec ≫ (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
            rw [hf]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(C, V))) :=
            Scheme.Hom.fromSpec_toSpec
              (π := π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) hVaff
  have hD : (pV ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
        (MvPolynomial.X s) = ⊤ := by
    have hpre : pV ⁻¹ᵁ p5ChartOpen s = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hxV : hVaff.fromSpec x ∈ V := by
        have hmem : hVaff.fromSpec x ∈ Set.range hVaff.fromSpec := ⟨x, rfl⟩
        simpa [IsAffineOpen.range_fromSpec hVaff] using hmem
      have hx : f (hVaff.fromSpec x) ∈ p5ChartOpen s := by
        have h := hVs hxV
        rw [curveChartOpen_def] at h
        exact h
      simpa [pV] using hx
    rw [p5ChartOpen_def] at hpre
    erw [Scheme.Hom.comp_preimage]
    exact hpre
  obtain ⟨z, hzs, hzpt, -⟩ :=
    projective_chart_normalized_point (R := ℂ) (A := Γ(C, V)) (ι := Fin 6) s pV hpV hD
  exact ⟨z, hzs, hzpt⟩

/-- Normalized coordinates of the chart piece `V` at coordinate `s`. -/
noncomputable def normalizedChartCoords
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.Opens) (hVaff : IsAffineOpen V) (s : Fin 6)
    (hVs : V ≤ curveChartOpen f s) :
    Fin 6 → Γ(C, V) := by
  classical
  letI : Algebra ℂ Γ(C, V) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V
  exact Classical.choose (normalizedChartExists π f hf V hVaff s hVs)

/-- The normalized coordinates are normalized at `s` and define the map `V → P^5`. -/
theorem normalizedChartCoords_spec
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.Opens) (hVaff : IsAffineOpen V) (s : Fin 6)
    (hVs : V ≤ curveChartOpen f s) :
    letI : Algebra ℂ Γ(C, V) :=
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V
    let z := normalizedChartCoords π f hf V hVaff s hVs
    z s = 1 ∧ ∃ hz : Ideal.span (Set.range z) = ⊤,
      hVaff.fromSpec ≫ f = projectiveCoordinatePoint (R := ℂ) z hz := by
  classical
  letI : Algebra ℂ Γ(C, V) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V
  exact Classical.choose_spec (normalizedChartExists π f hf V hVaff s hVs)

/-- The local map to `P^1 A` on an affine chart piece of `C`. -/
noncomputable def affineChartMap
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.affineOpens) (i j : Fin 6) (r : Fin 2)
    (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)) :
    V.1.toScheme ⟶ P1 A := by
  classical
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  letI : Algebra ℂ Γ(C, V.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
  haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
  let z := normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j r) hV
  let coords := p1ChartCoords z i j r
  exact V.2.isoSpec.hom ≫
    projectiveCoordinatePoint (R := A) coords (p1ChartCoords_span_top z i j r)

/-- Unfolding equation for `affineChartMap`. -/
theorem affineChartMap_def
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.affineOpens) (i j : Fin 6) (r : Fin 2)
    (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)) :
    letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
    letI : Algebra ℂ Γ(C, V.1) :=
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
    affineChartMap π f hf V i j r hV =
      V.2.isoSpec.hom ≫
        projectiveCoordinatePoint (R := A)
          (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
            (normalFormChartCoord i j r) hV) i j r)
          (p1ChartCoords_span_top
            (normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j r) hV) i j r) := by
  classical
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  letI : Algebra ℂ Γ(C, V.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
  haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
  rfl

/-- The local chart map is a morphism over `Spec A`. -/
theorem affineChartMap_base
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.affineOpens) (i j : Fin 6) (r : Fin 2)
    (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)) :
    affineChartMap π f hf V i j r hV ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      V.1.ι ≫ π := by
  classical
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  letI : Algebra ℂ Γ(C, V.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
  haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
  have hspecA : V.2.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) =
      V.1.ι ≫ π := by
    have hfs := Scheme.Hom.fromSpec_toSpec (π := π) V.2
    calc
      V.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1)))
          = V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ π) := by rw [hfs]
      _ = (V.2.isoSpec.hom ≫ V.2.fromSpec) ≫ π := by rw [Category.assoc]
      _ = V.1.ι ≫ π := by rw [V.2.isoSpec_hom_fromSpec]
  rw [affineChartMap_def]
  calc
    (V.2.isoSpec.hom ≫
        projectiveCoordinatePoint (R := A)
          (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
            (normalFormChartCoord i j r) hV) i j r)
          (p1ChartCoords_span_top _ i j r)) ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))
        = V.2.isoSpec.hom ≫
            (projectiveCoordinatePoint (R := A)
              (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
                (normalFormChartCoord i j r) hV) i j r)
              (p1ChartCoords_span_top _ i j r) ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
              rw [Category.assoc]
    _ = V.2.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) := by
              rw [projectiveCoordinatePoint_toBase]
    _ = V.1.ι ≫ π := hspecA

/-- The value of the local chart map on an affine test point which factors through
`V.isoSpec.hom`. -/
theorem affineChartMap_comp_eq
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V : C.affineOpens) (i j : Fin 6) (r : Fin 2)
    (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r))
    {B : Type} [CommRing B] [Algebra A B] :
    letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
    letI : Algebra ℂ Γ(C, V.1) :=
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
    ∀ (k : Spec (CommRingCat.of B) ⟶ V.1.toScheme)
      (φ : Γ(C, V.1) →ₐ[A] B),
      k ≫ V.2.isoSpec.hom = Spec.map (CommRingCat.ofHom φ.toRingHom) →
      k ≫ affineChartMap π f hf V i j r hV =
        projectiveCoordinatePoint (R := A)
          (fun l : Fin 2 =>
            φ (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
              (normalFormChartCoord i j r) hV) i j r l))
          (ideal_span_range_algHom_eq_top (R := A) φ
            (p1ChartCoords_span_top
              (normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j r) hV) i j r)) := by
  classical
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  letI : Algebra ℂ Γ(C, V.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
  haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
  intro k φ hφ
  rw [affineChartMap_def]
  calc
    k ≫ (V.2.isoSpec.hom ≫
        projectiveCoordinatePoint (R := A)
          (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
            (normalFormChartCoord i j r) hV) i j r)
          (p1ChartCoords_span_top _ i j r))
        = (k ≫ V.2.isoSpec.hom) ≫
            projectiveCoordinatePoint (R := A)
              (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
                (normalFormChartCoord i j r) hV) i j r)
              (p1ChartCoords_span_top _ i j r) := by rw [Category.assoc]
    _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          projectiveCoordinatePoint (R := A)
            (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
              (normalFormChartCoord i j r) hV) i j r)
            (p1ChartCoords_span_top _ i j r) := by rw [hφ]
    _ = projectiveCoordinatePoint (R := A)
          (fun l : Fin 2 =>
            φ (p1ChartCoords (normalizedChartCoords π f hf V.1 V.2
              (normalFormChartCoord i j r) hV) i j r l))
          (ideal_span_range_algHom_eq_top (R := A) φ
            (p1ChartCoords_span_top
              (normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j r) hV) i j r)) := by
          exact projectiveCoordinatePoint_map (R := A) φ _ _ _


/-- Projective coordinate points depend only on the coordinate family. -/
theorem projectiveCoordinatePoint_congr
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι]
    (x y : ι → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (hxy : x = y) :
    projectiveCoordinatePoint (R := R) x hx =
      projectiveCoordinatePoint (R := R) y hy := by
  subst hxy
  rfl

/-- Unfolding equation for `p1ChartCoords`. -/
theorem p1ChartCoords_def {B : Type} [CommRing B]
    (z : Fin 6 → B) (i j : Fin 6) (r : Fin 2) :
    p1ChartCoords z i j r = if r = 0 then ![1, z j] else ![z i, 1] := by
  rfl

/-- Unfolding equation for `normalFormChartCoord`. -/
theorem normalFormChartCoord_def (i j : Fin 6) (r : Fin 2) :
    normalFormChartCoord i j r = if r = 0 then i else j := by
  rfl

/-- A ring homomorphism commutes with `p1ChartCoords`. -/
theorem p1ChartCoords_map {B_V B : Type} [CommRing B_V] [CommRing B]
    (φ : B_V →+* B) (z : Fin 6 → B_V) (i j : Fin 6) (r : Fin 2) :
    p1ChartCoords (fun k => φ (z k)) i j r =
      fun l => φ (p1ChartCoords z i j r l) := by
  funext l
  fin_cases r <;> fin_cases l <;> simp [p1ChartCoords_def, map_one]

/-- On a normalized chart, `p1ChartCoords` is the pair of the `i`-th and `j`-th coordinates. -/
theorem p1ChartCoords_eq_pairCoords {B : Type} [CommRing B]
    (z : Fin 6 → B) (i j : Fin 6) (r : Fin 2)
    (hz : z (normalFormChartCoord i j r) = 1) :
    p1ChartCoords z i j r = fun l : Fin 2 => if l = 0 then z i else z j := by
  funext l
  fin_cases r <;> fin_cases l <;> simp [p1ChartCoords_def, normalFormChartCoord_def] at hz ⊢ <;> simp [hz]

/-- Two proportional coordinate families give the same projective coordinate point on the
projective line, provided their normalized coordinates equal `1`. -/
theorem projectiveCoordinatePoint_p1ChartCoords_of_proportional
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (a b : Fin 6 → B) (i j : Fin 6) (r s : Fin 2)
    (ha : a (normalFormChartCoord i j r) = 1) (hb : b (normalFormChartCoord i j s) = 1)
    (hprop : ∃ c : Bˣ, ∀ l, b l = (c : B) * a l) :
    projectiveCoordinatePoint (R := A) (p1ChartCoords a i j r)
        (p1ChartCoords_span_top a i j r) =
      projectiveCoordinatePoint (R := A) (p1ChartCoords b i j s)
        (p1ChartCoords_span_top b i j s) := by
  obtain ⟨c, hc⟩ := hprop
  have ha_pair := p1ChartCoords_eq_pairCoords a i j r ha
  have hb_pair := p1ChartCoords_eq_pairCoords b i j s hb
  have ha_span : Ideal.span
      (Set.range fun l : Fin 2 => if l = 0 then a i else a j) = ⊤ := by
    rw [← ha_pair]
    exact p1ChartCoords_span_top a i j r
  have hb_span : Ideal.span
      (Set.range fun l : Fin 2 => if l = 0 then b i else b j) = ⊤ := by
    rw [← hb_pair]
    exact p1ChartCoords_span_top b i j s
  have hpa : projectiveCoordinatePoint (R := A) (p1ChartCoords a i j r)
        (p1ChartCoords_span_top a i j r) =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then a i else a j) ha_span :=
    projectiveCoordinatePoint_congr _ _ _ _ ha_pair
  have hpb : projectiveCoordinatePoint (R := A) (p1ChartCoords b i j s)
        (p1ChartCoords_span_top b i j s) =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then b i else b j) hb_span :=
    projectiveCoordinatePoint_congr _ _ _ _ hb_pair
  have hres : projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then b i else b j) hb_span =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then a i else a j) ha_span := by
    refine projectiveCoordinatePoint_eq_of_unit_rescaling (R := A) _ _ hb_span ha_span c ?_
    intro l
    fin_cases l
    · simpa using hc i
    · simpa using hc j
  exact hpa.trans (hres.symm.trans hpb.symm)

end HodgeAtoms

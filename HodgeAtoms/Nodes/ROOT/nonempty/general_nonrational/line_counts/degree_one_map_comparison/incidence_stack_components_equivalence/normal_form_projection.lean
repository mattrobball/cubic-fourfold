module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.iso_of_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The standard affine chart `D₊(X_s)` of `P^5`. -/
noncomputable def p5ChartOpen (s : Fin 6) : (P5).Opens :=
  (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
      (MvPolynomial.X s)

/-- The inverse image of the standard chart `D₊(X_s)` under a map to `P^5`. -/
noncomputable def curveChartOpen {C : Scheme.{0}} (f : C ⟶ P5) (s : Fin 6) : C.Opens :=
  f ⁻¹ᵁ p5ChartOpen s

/-- Unfolding equation for `p5ChartOpen`. -/
theorem p5ChartOpen_def (s : Fin 6) :
    p5ChartOpen s =
      (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
          (MvPolynomial.X s) := by rfl

/-- Unfolding equation for `curveChartOpen`. -/
theorem curveChartOpen_def {C : Scheme.{0}} (f : C ⟶ P5) (s : Fin 6) :
    curveChartOpen f s = f ⁻¹ᵁ p5ChartOpen s := by rfl

/-- The preimage of a standard chart of `P^5` under a coordinate point whose coordinate is a
unit is everything. -/
theorem preimage_p5ChartOpen_eq_top_of_isUnit
    {B : Type} [CommRing B] [Algebra ℂ B]
    (w : Fin 6 → B) (hw : Ideal.span (Set.range w) = ⊤) (s : Fin 6) (hs : IsUnit (w s)) :
    (projectiveCoordinatePoint (R := ℂ) w hw) ⁻¹ᵁ p5ChartOpen s = ⊤ := by
  have h := projectiveCoordinatePoint_snd_preimage_basicOpen_eq_top (R := ℂ) w hw s hs
  rw [p5ChartOpen]
  erw [← Scheme.Hom.comp_preimage]
  exact h

/-- If the preimage of an open under `X.fromSpecResidueField x` is everything, then `x` lies in
that open. -/
theorem mem_of_preimage_fromSpecResidueField_eq_top
    {X : Scheme.{0}} (x : X) {U : X.Opens}
    (hU : (X.fromSpecResidueField x) ⁻¹ᵁ U = ⊤) : x ∈ U := by
  have hmem : x ∈ Set.range (X.fromSpecResidueField x).base := by
    rw [Scheme.range_fromSpecResidueField]
    rfl
  obtain ⟨y, hy⟩ := hmem
  have hyU : y ∈ (X.fromSpecResidueField x) ⁻¹ᵁ U := by
    rw [hU]
    trivial
  change (X.fromSpecResidueField x).base y ∈ U at hyU
  rwa [hy] at hyU

/-- If a linear combination of two coordinate vectors has both components zero, then the vector
of coefficients is zero whenever the determinant of the two vectors is nonzero. -/
theorem linear_combo_pair_eq_zero_of_det_ne_zero
    {K : Type} [Field K] (α β : Fin 6 → K) (i j : Fin 6)
    (hdet : α i * β j - α j * β i ≠ 0) (v : Fin 2 → K)
    (h0 : v 0 * α i + v 1 * β i = 0)
    (h1 : v 0 * α j + v 1 * β j = 0) :
    v = 0 := by
  have hz0 : (α i * β j - α j * β i) * v 0 = 0 := by
    have hcalc : (α i * β j - α j * β i) * v 0 =
        β j * (v 0 * α i + v 1 * β i) - β i * (v 0 * α j + v 1 * β j) := by
      ring
    rw [hcalc, h0, h1]
    ring
  have hz1 : (α i * β j - α j * β i) * v 1 = 0 := by
    have hcalc : (α i * β j - α j * β i) * v 1 =
        α i * (v 0 * α j + v 1 * β j) - α j * (v 0 * α i + v 1 * β i) := by
      ring
    rw [hcalc, h0, h1]
    ring
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hz0).resolve_left hdet
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hz1).resolve_left hdet
  funext k
  fin_cases k <;> simp [hv0, hv1]

/-- The two evaluation coordinate vectors cannot both vanish at indices `i` and `j`. -/
theorem linear_combo_pair_ne_zero
    {K : Type} [Field K] (α β : Fin 6 → K) (i j : Fin 6)
    (hdet : α i * β j - α j * β i ≠ 0) (v : Fin 2 → K)
    (hv : Ideal.span (Set.range v) = ⊤) :
    ¬ (v 0 * α i + v 1 * β i = 0 ∧ v 0 * α j + v 1 * β j = 0) := by
  rintro ⟨h0, h1⟩
  have hvzero := linear_combo_pair_eq_zero_of_det_ne_zero α β i j hdet v h0 h1
  have hspan : Ideal.span (Set.range v) = (⊥ : Ideal K) := by
    rw [hvzero]
    simp
  rw [hspan] at hv
  have htopbot : (⊤ : Ideal K) = (⊥ : Ideal K) := hv.symm
  have hmem : (1 : K) ∈ (⊥ : Ideal K) := by
    rw [← htopbot]
    trivial
  exact one_ne_zero (Ideal.mem_bot.mp hmem)

/-- At every point of `C`, the image under `f` lands in one of the two charts at the indices
`i` and `j`. -/
theorem curveChartOpen_sup_eq_top
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hfib : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of A)),
      ∃ e : pullback π t ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
        e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
          pullback.snd π t ∧
        Nonempty
          ((Scheme.Modules.pullback
              (e.inv ≫ pullback.fst π t ≫ f ≫ (standardProjectiveComparison 5).inv)).obj
            (standardProjectiveO1 5).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1))
    (σ₀ σ₁ : Spec (CommRingCat.of A) ⟶ C)
    (h₀ : σ₀ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (h₁ : σ₁ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤)
    (hσx : σ₀ ≫ f = projectiveCoordinatePoint (R := ℂ) x hx)
    (hσy : σ₁ ≫ f = projectiveCoordinatePoint (R := ℂ) y hy)
    (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i) :
    curveChartOpen f i ⊔ curveChartOpen f j = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro c _
  rw [TopologicalSpace.Opens.mem_sup]
  let K := C.residueField c
  let k := C.fromSpecResidueField c
  let φA : A →+* K := (Spec.preimage (k ≫ π)).hom
  letI : Algebra A K := φA.toAlgebra
  letI : Algebra ℂ K := ((algebraMap A K).comp (algebraMap ℂ A)).toAlgebra
  haveI : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hk : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
    have hpre : CommRingCat.ofHom (algebraMap A K) = Spec.preimage (k ≫ π) := by
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      rfl
    rw [hpre]
    exact (Spec.map_preimage (k ≫ π)).symm
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  obtain ⟨e, he, htw⟩ := hfib K t
  let h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ P5 :=
    e.inv ≫ pullback.fst π t ≫ f
  have hh' : e.hom ≫ h' = pullback.fst π t ≫ f := by
    dsimp only [h']
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨α, β, hαβ⟩ := linear_forms_of_fibreIso π f hf K e he htw
  have hlinK : ∀ (v : Fin 2 → K) (hv : Ideal.span (Set.range v) = ⊤),
      Ideal.span (Set.range fun l => v 0 * α l + v 1 * β l) = ⊤ ∧
        ∀ (hw : Ideal.span (Set.range fun l => v 0 * α l + v 1 * β l) = ⊤),
          projectiveCoordinatePoint (R := K) v hv ≫
              (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
            projectiveCoordinatePoint (R := ℂ)
              (fun l => v 0 * α l + v 1 * β l) hw := by
    intro v hv
    have h := hαβ K v hv
    simpa [h'] using h
  have hdet := field_fibre_minor_ne_zero π f K e he h' hh' α β hlinK
    σ₀ σ₁ h₀ h₁ x y hx hy hσx hσy i j hxi d hd
  obtain ⟨v, hv, hw, hpt⟩ :=
    field_point_fibre_formula π f K e he h' hh' α β hlinK k hk
  have hnotboth := linear_combo_pair_ne_zero α β i j hdet v hv
  by_cases hwi : v 0 * α i + v 1 * β i = 0
  · have hwj : v 0 * α j + v 1 * β j ≠ 0 := by
      intro hwj0
      exact hnotboth ⟨hwi, hwj0⟩
    right
    have hunit : IsUnit (v 0 * α j + v 1 * β j) := isUnit_iff_ne_zero.mpr hwj
    have hpre : (k ≫ f) ⁻¹ᵁ p5ChartOpen j = ⊤ := by
      rw [hpt]
      exact preimage_p5ChartOpen_eq_top_of_isUnit _ hw j hunit
    have hkpre : k ⁻¹ᵁ curveChartOpen f j = ⊤ := by
      rw [curveChartOpen, ← Scheme.Hom.comp_preimage]
      exact hpre
    exact mem_of_preimage_fromSpecResidueField_eq_top c hkpre
  · left
    have hunit : IsUnit (v 0 * α i + v 1 * β i) := isUnit_iff_ne_zero.mpr hwi
    have hpre : (k ≫ f) ⁻¹ᵁ p5ChartOpen i = ⊤ := by
      rw [hpt]
      exact preimage_p5ChartOpen_eq_top_of_isUnit _ hw i hunit
    have hkpre : k ⁻¹ᵁ curveChartOpen f i = ⊤ := by
      rw [curveChartOpen, ← Scheme.Hom.comp_preimage]
      exact hpre
    exact mem_of_preimage_fromSpecResidueField_eq_top c hkpre

end HodgeAtoms

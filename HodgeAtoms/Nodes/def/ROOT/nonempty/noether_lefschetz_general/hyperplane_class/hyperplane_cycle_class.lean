module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.Topology.VectorBundle.Thom.Class
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate_public.complexChartCoordinate
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.restrictedLinearSectionZeroLocus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison


/-!
# The cycle class of a hyperplane section of a smooth cubic fourfold

Let `X = V(F) ⊆ P^5_C` be a smooth cubic hypersurface, `T = X(C)` its complex points (a compact
complex manifold of dimension `4`, HodgeConjecture's `ComplexPoint`), and `H = V(ℓ)` a hyperplane,
`ℓ = ∑ a_j x_j`, not containing `X`. On the chart `X ∩ D₊(x_j)` the restricted linear section of
`L = O(1)|_X` is the regular function `ℓ / x_j`. The common zero set `Z(a)` of these functions is
defined for every `a` (`restrictedLinearSectionZeroLocus`); under the hypothesis that `H` does not
contain `X` it is the support `|D| = (X ∩ H)(C)` of the zero divisor of the section.

* `IsHyperplaneDivisorFundamentalClass`: a class `c ∈ H_6(|D|; ℤ)` is the fundamental class of the
  analytic divisor cycle of the section when, at every point `z` near which the section is
  `u · w^m` for a holomorphic chart `(w, w_1, w_2, w_3)` of `T` and a nowhere-zero holomorphic `u`,
  the local value of `c` in `H_6(|D|, |D| ∖ {z}; ℤ)` is `m` times the complex orientation class of
  the chart `(w_1, w_2, w_3)` of `|D|`. These are the regular points of `|D|`, and `m` is the
  vanishing multiplicity of the section along the component through `z`.
* `cochainModelComparison ℤ`: HodgeConjecture's `H^k(T; ℤ)` (where the integral first Chern
  class lives) identified with Tau Ceti's `TopCat.singularCohomology` over `ℤ`.
* `IsIntegralCapProduct`: Tau Ceti's cap product `TopCat.singularCap` of an integral cohomology
  class with a homology class (front-face/back-face formula `φ ⌢ σ = φ(σ|[0..p]) σ|[p..p+q]`).
* The main theorem: the fundamental class `[D]` exists and is unique, `c_1(L) ⌢ [T] = [D]` in
  `H_6(T; ℤ)` (so `c_1(L)` is the Poincaré dual of `[D]`), and every Poincaré dual of `[D]` has the
  same rational image as `c_1(L)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Bundle MonoidalCategory
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules (as in
-- `singularCoefficientChange` and the cup product at `k = ℤ`); Mathlib's
-- `ModuleCat.instMonoidalLinear` then gives the monoidal linearity the cap product needs.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

-- Mathlib's grading of `MvPolynomial` by total degree, as in `restricted_serre_bundle`.
attribute [local instance] MvPolynomial.gradedAlgebra


/-- A class `α ∈ H²(T, T ∖ S; ℤ)`, `T = X(C)`, `S = Z(a)` the zero set of the linear section, is
*locally the pullback of the positive generator along the section* when, on every chart
`W_j = (X ∩ D₊(x_j))(C)`, its restriction to `(W_j, W_j ∖ S)` is `f_j^* τ`. Here
`f_j = ℓ / x_j : (W_j, W_j ∖ S) → (ℂ, ℂ ∖ {0})` is the section in the frame `x_j` (a holomorphic
function, so a continuous `f` with these values exists and is unique) and
`τ ∈ H²(ℂ, ℂ ∖ {0}; ℤ)` is the generator with Kronecker pairing `1` on the complex local class
`standardComplexLocalClass ℤ 1` (unique, since that class generates the local homology). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.section_supported_class"]
def IsLinearSectionSupportedClass
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (a : Fin 6 → ℂ)
    (α : (TopPair.ofSubset
        (X := TopCat.of (ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
        (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) : Prop :=
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let D : Fin 6 → X.left.Opens := fun j =>
    (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)
  ∀ τ : (puncturedPair ℂ 1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (2 * 1),
    ((puncturedPair ℂ 1).singularKronecker ℤ (2 * 1) τ).hom
      ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) (2 * 1)).hom
        (standardComplexLocalClass ℤ 1)) = 1 →
  ∀ (j : Fin 6) (f : C(↥(Point.overOpen (D j) : Set (ComplexPoint X)), Fin 1 → ℂ))
    (hf : ∀ y, f y 0 = Point.evaluate (D j) (restrictedLinearSection F hF hhom a j) y.1),
    let Q := TopPair.ofSubset
      (X := TopCat.of ↥(Point.overOpen (D j) : Set (ComplexPoint X))) {y | f y ≠ 0}
    let inc : Q ⟶ TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ :=
      TopPair.ofSubsetMap
        (TopCat.ofHom (ContinuousMap.subtypeVal (Point.overOpen (D j)))) (fun y hy hS => hy (by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact (hf y).trans (hS j)))
    let ev : Q ⟶ puncturedPair ℂ 1 :=
      TopPair.ofSubsetMap (TopCat.ofHom f) (fun _ hy => hy)
    (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        inc 2).hom α =
      (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        ev 2).hom τ

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.projective_linear_section_eval_transition"]
private theorem projectiveLinearSection_eval_transition
    {R : Type*} [CommRing R] {A : Type} [CommRing A] [Algebra R A] [IsLocalRing A]
    {n : ℕ} (a : Fin (n + 1) → R) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
    let P : Over (Spec (CommRingCat.of A)) :=
      Over.mk (Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (𝒜 0))))
    ∀ (j k : Fin (n + 1)) (z : Point A P),
      z ∈ Point.overOpen (Proj.basicOpen 𝒜 (MvPolynomial.X j)) →
      z ∈ Point.overOpen (Proj.basicOpen 𝒜 (MvPolynomial.X k)) →
      let ell : MvPolynomial (Fin (n + 1)) A := ∑ l, algebraMap R A (a l) • MvPolynomial.X l
      Point.evaluate (Proj.basicOpen 𝒜 (MvPolynomial.X k))
          (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := A) k j)) z *
        Point.evaluate (Proj.basicOpen 𝒜 (MvPolynomial.X j))
          (Proj.awayToSection 𝒜 (MvPolynomial.X j)
            (HomogeneousLocalization.Away.mk 𝒜
              ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X A j))
              1 ell (by
                have hx : ∀ l : Fin (n + 1), MvPolynomial.X l ∈ 𝒜 1 := fun l =>
                  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X A l)
                have hℓ : ell ∈ 𝒜 1 :=
                  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hx l)
                simpa using hℓ))) z =
        Point.evaluate (Proj.basicOpen 𝒜 (MvPolynomial.X k))
          (Proj.awayToSection 𝒜 (MvPolynomial.X k)
            (HomogeneousLocalization.Away.mk 𝒜
              ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X A k))
              1 ell (by
                have hx : ∀ l : Fin (n + 1), MvPolynomial.X l ∈ 𝒜 1 := fun l =>
                  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X A l)
                have hℓ : ell ∈ 𝒜 1 :=
                  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hx l)
                simpa using hℓ))) z := by
  intro 𝒜 P j k z hzj hzk ell
  have hx : ∀ l : Fin (n + 1), MvPolynomial.X l ∈ 𝒜 1 := fun l =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X A l)
  have hell : ell ∈ 𝒜 1 :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hx l)
  let W : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X k * MvPolynomial.X j)
  have hWk : W ≤ Proj.basicOpen 𝒜 (MvPolynomial.X k) := by
    show Proj.basicOpen 𝒜 (MvPolynomial.X k * MvPolynomial.X j) ≤ _
    rw [Proj.basicOpen_mul]
    exact inf_le_left
  have hWj : W ≤ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
    show Proj.basicOpen 𝒜 (MvPolynomial.X k * MvPolynomial.X j) ≤ _
    rw [Proj.basicOpen_mul]
    exact inf_le_right
  have hzW : z ∈ Point.overOpen W := by
    have hj' : z.underlying ∈ Proj.basicOpen 𝒜 (MvPolynomial.X j) := hzj
    have hk' : z.underlying ∈ Proj.basicOpen 𝒜 (MvPolynomial.X k) := hzk
    show z.underlying ∈ W
    show z.underlying ∈ Proj.basicOpen 𝒜 (MvPolynomial.X k * MvPolynomial.X j)
    rw [Proj.basicOpen_mul]
    exact ⟨hk', hj'⟩
  have halg :
      HomogeneousLocalization.awayMap 𝒜 (hx j)
          (show MvPolynomial.X k * MvPolynomial.X j =
              MvPolynomial.X k * MvPolynomial.X j from rfl)
          (complexChartCoordinate (R := A) k j) *
        HomogeneousLocalization.awayMap 𝒜 (hx k)
          (show MvPolynomial.X k * MvPolynomial.X j =
              MvPolynomial.X j * MvPolynomial.X k from mul_comm _ _)
          (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell)) =
        HomogeneousLocalization.awayMap 𝒜 (hx j)
          (show MvPolynomial.X k * MvPolynomial.X j =
              MvPolynomial.X k * MvPolynomial.X j from rfl)
          (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell)) := by
    have hkj : complexChartCoordinate (R := A) k j =
        HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 (MvPolynomial.X j)
          (by simpa using hx j) :=
      complexChartCoordinate_eq_mk k j
    rw [hkj]
    simp only [HomogeneousLocalization.awayMap_mk, pow_one]
    refine (HomogeneousLocalization.ext_iff_val _ _).mpr ?_
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul, pow_one]
    ring
  have hsec :
      (Proj 𝒜).presheaf.map (homOfLE hWk).op
            (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := A) k j)) *
          (Proj 𝒜).presheaf.map (homOfLE hWj).op
            (Proj.awayToSection 𝒜 (MvPolynomial.X j)
              (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))) =
        (Proj 𝒜).presheaf.map (homOfLE hWk).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X k)
            (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))) := by
    have hr1 : (Proj 𝒜).presheaf.map (homOfLE hWk).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := A) k j)) =
        Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X j)
          (HomogeneousLocalization.awayMap 𝒜 (hx j)
            (show MvPolynomial.X k * MvPolynomial.X j =
                MvPolynomial.X k * MvPolynomial.X j from rfl)
            (complexChartCoordinate (R := A) k j)) := by
      have h := Proj.awayMap_awayToSection 𝒜 (hx j)
        (show MvPolynomial.X k * MvPolynomial.X j =
            MvPolynomial.X k * MvPolynomial.X j from rfl)
      have happ := ConcreteCategory.congr_hom h (complexChartCoordinate (R := A) k j)
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at happ
      exact happ.symm
    have hr2 : (Proj 𝒜).presheaf.map (homOfLE hWj).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X j)
            (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))) =
        Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X j)
          (HomogeneousLocalization.awayMap 𝒜 (hx k)
            (show MvPolynomial.X k * MvPolynomial.X j =
                MvPolynomial.X j * MvPolynomial.X k from mul_comm _ _)
            (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))) := by
      have h := Proj.awayMap_awayToSection 𝒜 (hx k)
        (show MvPolynomial.X k * MvPolynomial.X j =
            MvPolynomial.X j * MvPolynomial.X k from mul_comm _ _)
      have happ := ConcreteCategory.congr_hom h
        (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at happ
      exact happ.symm
    have hr3 : (Proj 𝒜).presheaf.map (homOfLE hWk).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X k)
            (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))) =
        Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X j)
          (HomogeneousLocalization.awayMap 𝒜 (hx j)
            (show MvPolynomial.X k * MvPolynomial.X j =
                MvPolynomial.X k * MvPolynomial.X j from rfl)
            (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))) := by
      have h := Proj.awayMap_awayToSection 𝒜 (hx j)
        (show MvPolynomial.X k * MvPolynomial.X j =
            MvPolynomial.X k * MvPolynomial.X j from rfl)
      have happ := ConcreteCategory.congr_hom h
        (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at happ
      exact happ.symm
    rw [hr1, hr2, hr3]
    have h2 := congrArg
      (fun t => Proj.awayToSection 𝒜 (MvPolynomial.X k * MvPolynomial.X j) t) halg
    simpa using h2
  have e1 := Point.evaluate_res hWk
    (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := A) k j)) z hzW
  have e2 := Point.evaluate_res hWj
    (Proj.awayToSection 𝒜 (MvPolynomial.X j)
      (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))) z hzW
  have e3 := Point.evaluate_res hWk
    (Proj.awayToSection 𝒜 (MvPolynomial.X k)
      (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))) z hzW
  rw [e1, e2, e3]
  have hprod := congrArg (fun s => Point.evaluate W s z) hsec
  rw [← Point.evaluationHom_apply W ⟨z, hzW⟩, ← Point.evaluationHom_apply W ⟨z, hzW⟩] at hprod
  rw [map_mul] at hprod
  rw [← Point.evaluationHom_apply W ⟨z, hzW⟩, ← Point.evaluationHom_apply W ⟨z, hzW⟩,
    ← Point.evaluationHom_apply W ⟨z, hzW⟩]
  exact hprod

private theorem restrictedLinearSection_eval_transition
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (a : Fin 6 → ℂ) :
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let i := cubicHypersurfaceInclusion F hF hhom
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let D : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let g : Fin 6 → ∀ k : Fin 6, Γ(X.left, D k) := fun j k =>
      i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := ℂ) k j))
    ∀ j k (z : ComplexPoint X), z ∈ Point.overOpen (D j) → z ∈ Point.overOpen (D k) →
      Point.evaluate (D k) (g j k) z *
          Point.evaluate (D j) (restrictedLinearSection F hF hhom a j) z =
        Point.evaluate (D k) (restrictedLinearSection F hF hhom a k) z := by
  intro X i 𝒜 D g j k z hzj hzk
  let P5 : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0))))
  let e := Classical.choose cubicAmbientProjectiveSpaceComparison
  have he := Classical.choose_spec cubicAmbientProjectiveSpaceComparison
  have hstructure := cubicHypersurfaceStructureMapFactorization F hF hhom e he
  let iOver : X ⟶ P5 := Over.homMk i (by
    change i ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0)))) = X.hom
    calc
      i ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0)))) =
          i ≫ e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) := by
        rw [← he]
      _ = X.hom := hstructure)
  let Uj : P5.left.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X j)
  let Uk : P5.left.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X k)
  have hx : ∀ l : Fin 6, MvPolynomial.X l ∈ 𝒜 1 := fun l =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ l)
  let ell : MvPolynomial (Fin 6) ℂ := ∑ l, a l • MvPolynomial.X l
  have hell : ell ∈ 𝒜 1 :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hx l)
  let gjk : Γ(P5.left, Uk) :=
    Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate (R := ℂ) k j)
  let sj : Γ(P5.left, Uj) :=
    Proj.awayToSection 𝒜 (MvPolynomial.X j)
      (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 ell (by simpa using hell))
  let sk : Γ(P5.left, Uk) :=
    Proj.awayToSection 𝒜 (MvPolynomial.X k)
      (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 ell (by simpa using hell))
  let z' : Point ℂ P5 := Point.map iOver z
  have hzjBase : z ∈ Point.overOpen (i ⁻¹ᵁ Uj) := by
    simpa [D, Uj] using hzj
  have hzkBase : z ∈ Point.overOpen (i ⁻¹ᵁ Uk) := by
    simpa [D, Uk] using hzk
  have hzj' : z' ∈ Point.overOpen Uj := by
    apply (Point.mem_overOpen_map_iff iOver z Uj).2
    change z ∈ Point.overOpen (i ⁻¹ᵁ Uj)
    exact hzjBase
  have hzk' : z' ∈ Point.overOpen Uk := by
    apply (Point.mem_overOpen_map_iff iOver z Uk).2
    change z ∈ Point.overOpen (i ⁻¹ᵁ Uk)
    exact hzkBase
  change Point.evaluate (iOver.left ⁻¹ᵁ Uk) (iOver.left.app _ gjk) z *
      Point.evaluate (iOver.left ⁻¹ᵁ Uj) (iOver.left.app _ sj) z =
    Point.evaluate (iOver.left ⁻¹ᵁ Uk) (iOver.left.app _ sk) z
  rw [← Point.evaluate_map iOver Uk gjk z, ← Point.evaluate_map iOver Uj sj z,
    ← Point.evaluate_map iOver Uk sk z]
  exact projectiveLinearSection_eval_transition a j k z' hzj' hzk'

private def lineThomChartProjection
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {M : Type} [TopologicalSpace M] {ι : Type}
    (Z : VectorBundleCore 𝕜 M 𝕜 ι) (j : ι) :
    TauCeti.thomPairOver 𝕜 Z.Fiber (Z.baseSet j) ⟶ puncturedPair 𝕜 1 :=
  ((Z.localTriv j).thomPairOverIso 𝕜 (W := Z.baseSet j) (fun _ h => h)).hom ≫
    TauCeti.prodThomPairSnd (Z.baseSet j) 𝕜 ≫
    TopPair.ofSubsetMap
      (TopCat.ofHom ⟨fun (c : 𝕜) (_ : Fin 1) => c, continuous_pi fun _ => continuous_id⟩)
      (fun c hc h => hc (congrFun (show (fun _ : Fin 1 => c) = 0 from h) 0))

/-- The local class `τ` pairs to one with the image of
`AlgebraicTopology.Singular.standardComplexLocalClass ℤ 1` under the relative homology
comparison, and `u` restricts on each chart to the pullback of `τ` along its fiber coordinate. -/
private def IsNormalizedComplexLineThomClass
    {M : Type} [TopologicalSpace M] {ι : Type} (Z : VectorBundleCore ℂ M ℂ ι)
    (u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) 2)
    (τ : (puncturedPair ℂ 1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :
    Prop :=
  let U := ModuleCat.of ℤ ℤ
  ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ).hom
      ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
        (AlgebraicTopology.Singular.standardComplexLocalClass ℤ 1)) = 1 ∧
    ∀ j,
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
        (TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
          (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)) 2).hom u =
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
        (lineThomChartProjection (𝕜 := ℂ) Z j) 2).hom τ

private theorem puncturedComplexOne_normalized_class_unique
    {τ₁ τ₂ : (puncturedPair ℂ 1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2}
    (hτ₁ : ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ₁).hom
      ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
        (standardComplexLocalClass ℤ 1)) = 1)
    (hτ₂ : ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ₂).hom
      ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
        (standardComplexLocalClass ℤ 1)) = 1) :
    τ₁ = τ₂ := by
  let U : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let eIso : BU ≅ U := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let hF : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let Pℂ : TopPair.{0} := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  have hSpan : ∃ ωClass : Pℂ.singularCohomology BU ℤ BU 2,
      Submodule.span ℤ {ωClass} = ⊤ := by
    have hP : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)),
        ∃ ωClass : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _ L BU 2,
          Submodule.span ℤ {ωClass} = ⊤ := by
      have hPre :
          ∃ ωClass : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _
              Linear.preadditiveIntLinear BU 2,
            Submodule.span ℤ {ωClass} = ⊤ :=
        ⟨Complex.orientation.localCohomologyClass hF,
          Complex.orientation.span_localCohomologyClass hF⟩
      intro L
      have hEq : Linear.preadditiveIntLinear = L := by
        cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
        cases L
        congr
        funext X Y
        exact Subsingleton.elim _ _
      exact hEq ▸ hPre
    exact hP ModuleCat.Algebra.instLinear
  obtain ⟨ωClass, hωSpan⟩ := hSpan
  let Q := puncturedPair ℂ 1
  let K := TopPair.toSSetPair.obj Q
  let ch : K.chainComplex U ≅ K.chainComplex BU :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K
  let vA : (K.chainComplex BU).linearYonedaObj ℤ BU ≅
      (K.chainComplex BU).linearYonedaObj ℤ U :=
    { hom := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom
      inv := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.inv
      hom_inv_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, eIso.hom_inv_id,
          ChainComplex.linearYonedaObjMap_id]
      inv_hom_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, eIso.inv_hom_id,
          ChainComplex.linearYonedaObjMap_id] }
  let vB : (K.chainComplex BU).linearYonedaObj ℤ U ≅ (K.chainComplex U).linearYonedaObj ℤ U :=
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).mapIso ch.op
  let pairCohULift : Q.singularCohomology BU ℤ BU 2 ≅ Q.singularCohomology U ℤ U 2 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso (vA ≪≫ vB)
  let invPair : Pℂ ⟶ Q :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun (c : ℂ) (_ : Fin 1) => c, continuous_pi fun _ => continuous_id⟩)
      (fun c hc h => hc (congrFun (show (fun _ : Fin 1 => c) = 0 from h) 0))
  have hcomp_id : (puncturedOneToComplexPair ℂ) ≫ invPair = 𝟙 Q := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [puncturedOneToComplexPair_def]
    rfl
  let g : Q.singularCohomology U ℤ U 2 :=
    pairCohULift.hom.hom
      ((TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU)
        (puncturedOneToComplexPair ℂ) 2).hom ωClass)
  have hgen : ∀ τ : Q.singularCohomology U ℤ U 2, τ ∈ Submodule.span ℤ {g} := by
    intro τ
    let β : Pℂ.singularCohomology BU ℤ BU 2 :=
      (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU) invPair 2).hom
        (pairCohULift.inv.hom τ)
    have hmem : β ∈ Submodule.span ℤ {ωClass} := by
      rw [hωSpan]
      trivial
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
    refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
    have h1 : (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU)
        (puncturedOneToComplexPair ℂ) 2).hom β = pairCohULift.inv.hom τ := by
      dsimp only [β]
      rw [← TopPair.singularCohomologyMap_comp_apply, hcomp_id, TopPair.singularCohomologyMap_id]
      rfl
    have h2 : pairCohULift.hom.hom
        ((TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU)
          (puncturedOneToComplexPair ℂ) 2).hom β) = τ := by
      rw [h1]
      exact ConcreteCategory.congr_hom pairCohULift.inv_hom_id τ
    rw [← hk, LinearMap.map_smul, LinearMap.map_smul] at h2
    exact h2
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp (hgen τ₁)
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp (hgen τ₂)
  let c : ℤ :=
    (Q.singularKronecker ℤ 2 g).hom
      ((relativeHomologyTauCetiIso ℤ Q 2).hom (standardComplexLocalClass ℤ 1))
  have hc₁ : k₁ * c = 1 := by
    have h := hτ₁
    rw [← hk₁, LinearMap.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply] at h
    simpa [c, smul_eq_mul] using h
  have hc₂ : k₂ * c = 1 := by
    have h := hτ₂
    rw [← hk₂, LinearMap.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply] at h
    simpa [c, smul_eq_mul] using h
  have hk_eq : k₁ = k₂ :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hc₁) (hc₁.trans hc₂.symm)
  rw [← hk₁, ← hk₂, hk_eq]

private theorem exists_normalizedComplexLineThomClass_euler_neg_tauCeti
    {M : Type} [TopologicalSpace M] [CompactSpace M] {ι : Type}
    (Z : VectorBundleCore ℂ M ℂ ι) :
    letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
    let o : TauCeti.VectorBundleOrientation ℂ Z.Fiber (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ Z.Fiber).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    ∃ (u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) 2)
      (τ₀ : (puncturedPair ℂ 1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2),
      IsNormalizedComplexLineThomClass Z u τ₀ ∧
      (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ℂ Z.Fiber 2).hom u =
        -((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ (TopCat.of M)).1).hom
          (o.eulerClass Complex.finrank_real_complex) := by
  let : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  let U : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let eIso : BU ≅ U := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let o : TauCeti.VectorBundleOrientation ℂ Z.Fiber (Fin (1 + 1)) :=
    (TauCeti.VectorBundleOrientation.complex ℂ Z.Fiber).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
  let hF : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let Pℂ : TopPair.{0} := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  let X : TopCat.{0} := TopCat.of M
  let KX := TopCat.toSSet.obj X
  let P := TauCeti.thomPair ℂ Z.Fiber
  let KP := TopPair.toSSetPair.obj P
  let chX : KX.chainComplex U ⟶ KX.chainComplex BU :=
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app KX).hom
  let spaceCochULift : X.singularCochainComplex BU ℤ BU ⟶ X.singularCochainComplex U ℤ U :=
    (KX.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map chX.op
  -- Transport `Complex.orientation.localCohomologyClass hF`, `o.thomClass hF`, and
  -- the `ULift ℤ ≅ ℤ` comparison of `o.eulerClass hF` to the ambient `ModuleCat.Algebra.instLinear`.
  have hLocal :
      ∃ (ωClass : Pℂ.singularCohomology BU ℤ BU 2)
        (uTC : P.singularCohomology BU ℤ BU 2),
        (Pℂ.singularKronecker ℤ 2 ωClass).hom
            (Complex.orientation.localOrientation hF).val = 1 ∧
        (∀ j,
          (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU)
            (TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
              (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)) 2).hom uTC =
          (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU)
            (lineThomChartProjection (𝕜 := ℂ) Z j ≫ (puncturedOneToComplexPair ℂ)) 2).hom ωClass) ∧
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF) =
          (HomologicalComplex.homologyMap spaceCochULift 2).hom
            ((TauCeti.eulerClass BU ℤ BU ℂ Z.Fiber 2).hom uTC) := by
    have hLinearEq : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := by
      intro L₁ L₂
      cases L₁
      cases L₂
      congr
      funext A B
      exact Subsingleton.elim _ _
    have hPre :
        ∃ (ωClass : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _
            Linear.preadditiveIntLinear BU 2)
          (uTC : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P BU ℤ _
            Linear.preadditiveIntLinear BU 2),
          (@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _ BU BU Pℂ ℤ _
              Linear.preadditiveIntLinear 2 ωClass).hom
              (Complex.orientation.localOrientation hF).val = 1 ∧
          (∀ j,
            (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
                Linear.preadditiveIntLinear BU _ _
              (TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
                (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)) 2).hom uTC =
            (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
                Linear.preadditiveIntLinear BU _ _
              (lineThomChartProjection (𝕜 := ℂ) Z j ≫ (puncturedOneToComplexPair ℂ)) 2).hom ωClass) ∧
          HEq
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF))
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
                ((@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                    Linear.preadditiveIntLinear (KX.chainComplex BU) _ _ eIso.hom) ≫
                  (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                    Linear.preadditiveIntLinear U).map chX.op)).hom
              ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ Linear.preadditiveIntLinear BU
                _ _ ℂ _ _ Z.Fiber _ _ _ _ _ _ 2).hom uTC)) := by
      refine ⟨Complex.orientation.localCohomologyClass hF, o.thomClass hF,
        Complex.orientation.kronecker_localCohomologyClass hF, ?_, ?_⟩
      · intro j
        let e := Z.localTriv j
        have : MemTrivializationAtlas e := ⟨j, rfl⟩
        have : e.IsLinear ℝ :=
          ⟨fun b hb => ⟨fun x y => (e.linear ℂ hb).map_add x y,
            fun c x => by simpa [Complex.real_smul] using (e.linear ℂ hb).map_smul (c : ℂ) x⟩⟩
        have ho_j : ∀ b (hb : b ∈ Z.baseSet j),
            e.mapOrientation (Fin (1 + 1)) hb (o b) = Complex.orientation := by
          intro b hb
          have h := TauCeti.VectorBundleOrientation.mapOrientation_reindex_complex
            (F := ℂ) (E := Z.Fiber) (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1)) e hb
          rw [h]
          exact TauCeti.reindex_complexOrientation_complex
        have htc := o.singularCohomologyMap_thomPairOver_thomClass hF e
          (subset_refl (Z.baseSet j)) ho_j
        have hleft_map : TauCeti.thomPairOverMap ℂ Z.Fiber (Set.subset_univ (Z.baseSet j)) ≫
            (TauCeti.thomPairOverUnivIso ℂ Z.Fiber).hom =
            TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
              (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j) := by
          refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
          simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
          erw [TauCeti.thomPairOverUnivIso_hom_fst_apply, TopCat.restrictPreimagePairMap_fst_apply]
          exact congrArg Subtype.val
            (TauCeti.thomPairOverMap_fst_apply ℂ Z.Fiber (Set.subset_univ (Z.baseSet j)) v)
        have hright_map : (e.thomPairOverIso ℝ (W := Z.baseSet j) (subset_refl _)).hom ≫
            TauCeti.prodThomPairSnd (Z.baseSet j) ℂ =
            lineThomChartProjection (𝕜 := ℂ) Z j ≫ (puncturedOneToComplexPair ℂ) := by
          refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
          rw [puncturedOneToComplexPair_def]
          simp only [lineThomChartProjection, TopPair.Hom.fst_comp, TopCat.comp_app]
          erw [TopPair.ofSubsetMap_fst_apply,
            TauCeti.prodThomPairSnd_fst_apply, TauCeti.prodThomPairSnd_fst_apply,
            Bundle.Trivialization.thomPairOverIso_hom_fst_apply,
            Bundle.Trivialization.thomPairOverIso_hom_fst_apply]
        rw [hleft_map, hright_map] at htc
        exact htc
      · have hGen : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ))
            (c₁ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L₁ BU X 2)
            (c₂ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L₂ BU X 2),
            HEq c₁ c₂ →
            HEq
              (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
                  ((@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L₁
                      (KX.chainComplex BU) _ _ eIso.hom) ≫
                    (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L₁
                      U).map chX.op)).hom c₁)
              (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
                  ((@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L₂
                      (KX.chainComplex BU) _ _ eIso.hom) ≫
                    (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L₂
                      U).map chX.op)).hom c₂) := by
          intro L₁ L₂ c₁ c₂ hc
          obtain rfl : L₁ = L₂ := hLinearEq L₁ L₂
          obtain rfl := eq_of_heq hc
          rfl
        have hCoch : (singularCochainULiftIso ℤ X).1.hom =
            (@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                ModuleCat.instLinear (KX.chainComplex BU) _ _ eIso.hom) ≫
              (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                ModuleCat.instLinear U).map chX.op := rfl
        have hM :
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF) =
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
                ((@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                    ModuleCat.instLinear (KX.chainComplex BU) _ _ eIso.hom) ≫
                  (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _
                    ModuleCat.instLinear U).map chX.op)).hom
              (o.eulerClass hF) := by
          rw [Functor.mapIso_hom, hCoch]
          rfl
        rw [← o.eulerClass_def]
        exact (heq_of_eq hM).trans (hGen ModuleCat.instLinear Linear.preadditiveIntLinear
          (o.eulerClass hF) (o.eulerClass hF) HEq.rfl)
    have hP : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)),
        ∃ (ωClass : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _ L BU 2)
          (uTC : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P BU ℤ _ L BU 2),
          (@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _ BU BU Pℂ ℤ _ L 2 ωClass).hom
              (Complex.orientation.localOrientation hF).val = 1 ∧
          (∀ j,
            (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L BU _ _
              (TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
                (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)) 2).hom uTC =
            (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L BU _ _
              (lineThomChartProjection (𝕜 := ℂ) Z j ≫ (puncturedOneToComplexPair ℂ)) 2).hom ωClass) ∧
          HEq
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF))
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
                ((@ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L
                    (KX.chainComplex BU) _ _ eIso.hom) ≫
                  (@TauCeti.ChainComplex.linearYonedaFunctor (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ _ _ L
                    U).map chX.op)).hom
              ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L BU
                _ _ ℂ _ _ Z.Fiber _ _ _ _ _ _ 2).hom uTC)) := by
      intro L
      have hEq : Linear.preadditiveIntLinear = L := hLinearEq _ _
      exact hEq ▸ hPre
    obtain ⟨ωClass, uTC, h1, h2, h3⟩ := hP ModuleCat.Algebra.instLinear
    exact ⟨ωClass, uTC, h1, h2, eq_of_heq h3⟩
  obtain ⟨ωClass, uTC, hωKron, huTC, heuler_tc⟩ := hLocal
  let pairCochULift (Q : TopPair.{0}) :
      Q.singularCochainComplex BU ℤ BU ≅ Q.singularCochainComplex U ℤ U :=
    let K := TopPair.toSSetPair.obj Q
    let ch : K.chainComplex U ≅ K.chainComplex BU :=
      ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K
    let vA : (K.chainComplex BU).linearYonedaObj ℤ BU ≅
        (K.chainComplex BU).linearYonedaObj ℤ U :=
      { hom := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom
        inv := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.inv
        hom_inv_id := by
          rw [← ChainComplex.linearYonedaObjMap_comp, eIso.hom_inv_id,
            ChainComplex.linearYonedaObjMap_id]
        inv_hom_id := by
          rw [← ChainComplex.linearYonedaObjMap_comp, eIso.inv_hom_id,
            ChainComplex.linearYonedaObjMap_id] }
    let vB : (K.chainComplex BU).linearYonedaObj ℤ U ≅ (K.chainComplex U).linearYonedaObj ℤ U :=
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).mapIso ch.op
    vA ≪≫ vB
  let pairCohULift (Q : TopPair.{0}) :
      Q.singularCohomology BU ℤ BU 2 ≅ Q.singularCohomology U ℤ U 2 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
      (pairCochULift Q)
  let τ_tc : (puncturedPair ℂ 1).singularCohomology BU ℤ BU 2 :=
    (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU) (puncturedOneToComplexPair ℂ) 2).hom
      ωClass
  let τ₀ : (puncturedPair ℂ 1).singularCohomology U ℤ U 2 :=
    -((pairCohULift (puncturedPair ℂ 1)).hom τ_tc)
  let u₀ : P.singularCohomology U ℤ U 2 := -((pairCohULift P).hom uTC)
  have hNatULift : ∀ {Q₁ Q₂ : TopPair.{0}} (f : Q₁ ⟶ Q₂)
      (α : Q₂.singularCohomology BU ℤ BU 2),
      (pairCohULift Q₁).hom
          ((TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU) f 2).hom α) =
        (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) f 2).hom
          ((pairCohULift Q₂).hom α) := by
    intro Q₁ Q₂ f α
    let K₁ := TopPair.toSSetPair.obj Q₁
    let K₂ := TopPair.toSSetPair.obj Q₂
    let fS := TopPair.toSSetPair.map f
    let fBU : K₁.chainComplex BU ⟶ K₂.chainComplex BU :=
      ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj BU).map fS
    let fU : K₁.chainComplex U ⟶ K₂.chainComplex U :=
      ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj U).map fS
    let ch₁ : K₁.chainComplex U ⟶ K₁.chainComplex BU :=
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K₁).hom
    let ch₂ : K₂.chainComplex U ⟶ K₂.chainComplex BU :=
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K₂).hom
    have hch : ch₁ ≫ fBU = fU ≫ ch₂ :=
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.inv).naturality fS).symm
    have h1 : (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map fBU.op ≫
        (K₁.chainComplex BU).linearYonedaObjMap ℤ eIso.hom =
        (K₂.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map fBU.op := by
      ext m g
      change (((K₁.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom
          ((((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map fBU.op).f m).hom g) =
        (((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map fBU.op).f m).hom
          ((((K₂.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom g)
      erw [TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply,
        ChainComplex.linearYonedaObjMap_f_hom_apply,
        ChainComplex.linearYonedaObjMap_f_hom_apply,
        TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply]
      exact Category.assoc _ _ _
    have h2 : (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map fBU.op ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map ch₁.op =
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map ch₂.op ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map fU.op := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact congrArg Quiver.Hom.op hch
    have hcoch : TopPair.singularCochainComplexMap (R := BU) (k := ℤ) (M := BU) f ≫
        (pairCochULift Q₁).hom =
        (pairCochULift Q₂).hom ≫
        TopPair.singularCochainComplexMap (R := U) (k := ℤ) (M := U) f := by
      change (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map fBU.op ≫
          ((K₁.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
            (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map ch₁.op) =
        ((K₂.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
            (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map ch₂.op) ≫
          (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map fU.op
      erw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
    have hhom := congrArg (fun g => HomologicalComplex.homologyMap g 2) hcoch
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
    exact ConcreteCategory.congr_hom hhom α
  have hKronULift : ∀ (Q : TopPair.{0})
      (α : Q.singularCohomology BU ℤ BU 2)
      (x : (Q.singularHomology BU 2 : ModuleCat.{0} ℤ)),
      (Q.singularKronecker ℤ 2 ((pairCohULift Q).hom α)).hom
          ((relativeHomologyTauCetiIso ℤ Q 2).hom ((relativeHomologyULiftIntegralIso Q 2).hom x)) =
        ((Q.singularKronecker ℤ 2 α).hom x).down := by
    intro Q α x
    let K := TopPair.toSSetPair.obj Q
    let ch : K.chainComplex U ⟶ K.chainComplex BU :=
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K).hom
    let chInv : K.chainComplex BU ⟶ K.chainComplex U :=
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso).app K).hom
    let vA : (K.chainComplex BU).linearYonedaObj ℤ BU ⟶ (K.chainComplex BU).linearYonedaObj ℤ U :=
      (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom
    let vB : (K.chainComplex BU).linearYonedaObj ℤ U ⟶ (K.chainComplex U).linearYonedaObj ℤ U :=
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map ch.op
    have hsplit : (pairCohULift Q).hom α =
        (HomologicalComplex.homologyMap vB 2).hom ((HomologicalComplex.homologyMap vA 2).hom α) := by
      change (HomologicalComplex.homologyMap (vA ≫ vB) 2).hom α = _
      rw [HomologicalComplex.homologyMap_comp]
      rfl
    have hx : (relativeHomologyTauCetiIso ℤ Q 2).hom ((relativeHomologyULiftIntegralIso Q 2).hom x) =
        (HomologicalComplex.homologyMap chInv 2).hom x := by
      unfold relativeHomologyULiftIntegralIso
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map, ModuleCat.hom_comp, LinearMap.comp_apply,
        Iso.inv_hom_id_apply]
      congr 2
      apply congrArg (HomologicalComplex.homologyMap · 2)
      simp [chInv, eIso, K]
    rw [hsplit, hx]
    have hnatB : Q.singularKronecker ℤ 2
        ((HomologicalComplex.homologyMap vB 2).hom ((HomologicalComplex.homologyMap vA 2).hom α)) =
        HomologicalComplex.homologyMap ch 2 ≫
          TauCeti.ChainComplex.kronecker ℤ (K.chainComplex BU) U 2
            ((HomologicalComplex.homologyMap vA 2).hom α) := by
      rw [TopPair.singularKronecker_def]
      exact TauCeti.ChainComplex.kronecker_naturality ch 2 _
    have hnatA : TauCeti.ChainComplex.kronecker ℤ (K.chainComplex BU) U 2
        ((HomologicalComplex.homologyMap vA 2).hom α) =
        Q.singularKronecker ℤ 2 α ≫ eIso.hom := by
      rw [TopPair.singularKronecker_def]
      exact TauCeti.ChainComplex.kronecker_coefficient_naturality eIso.hom 2 α
    rw [hnatB, hnatA]
    have hcancel : (HomologicalComplex.homologyMap ch 2).hom
        ((HomologicalComplex.homologyMap chInv 2).hom x) = x := by
      change (HomologicalComplex.homologyMap chInv 2 ≫ HomologicalComplex.homologyMap ch 2).hom x = x
      rw [← HomologicalComplex.homologyMap_comp]
      have hcomp : chInv ≫ ch = 𝟙 (K.chainComplex BU) := by
        simp [chInv, ch]
      rw [hcomp, HomologicalComplex.homologyMap_id]
      rfl
    change eIso.hom.hom ((Q.singularKronecker ℤ 2 α).hom
      ((HomologicalComplex.homologyMap ch 2).hom
        ((HomologicalComplex.homologyMap chInv 2).hom x))) = _
    rw [hcancel]
    rfl
  have hτ₀ : ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ₀).hom
      ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
        (standardComplexLocalClass ℤ 1)) = 1 := by
    dsimp only [τ₀, τ_tc]
    rw [map_neg, ModuleCat.hom_neg, LinearMap.neg_apply, hNatULift (puncturedOneToComplexPair ℂ),
      TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]
    have hnat_hom := ConcreteCategory.congr_hom
      (relativeHomologyTauCetiIso_naturality ℤ (puncturedOneToComplexPair ℂ) 2)
      (standardComplexLocalClass ℤ 1)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat_hom
    change -((Pℂ.singularKronecker ℤ 2 ((pairCohULift Pℂ).hom ωClass)).hom
      ((TopPair.singularHomologyMap (puncturedOneToComplexPair ℂ) U 2).hom
        ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
          (standardComplexLocalClass ℤ 1)))) = 1
    rw [← hnat_hom]
    have hsign := complexOrientation_localOrientation_eq_neg_standardComplexLocalClass
    have hstd : relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1) =
        -((relativeHomologyULiftIntegralIso Pℂ 2).hom
          (Complex.orientation.localOrientation hF).val) := by
      rw [hsign, neg_neg]
    change -((Pℂ.singularKronecker ℤ 2 ((pairCohULift Pℂ).hom ωClass)).hom
      ((relativeHomologyTauCetiIso ℤ Pℂ 2).hom
        (relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1)))) = 1
    rw [hstd, map_neg, map_neg, neg_neg, hKronULift Pℂ, hωKron]
    rfl
  have hu₀ : ∀ j,
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
        (TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
          (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)) 2).hom u₀ =
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
        (lineThomChartProjection (𝕜 := ℂ) Z j) 2).hom τ₀ := by
    intro j
    have htc := huTC j
    rw [TopPair.singularCohomologyMap_comp_apply] at htc
    have htc_lift := congrArg (pairCohULift (TauCeti.thomPairOver ℂ Z.Fiber (Z.baseSet j))).hom htc
    rw [hNatULift, hNatULift] at htc_lift
    dsimp only [u₀, τ₀, τ_tc]
    rw [map_neg, map_neg]
    exact congrArg Neg.neg htc_lift
  refine ⟨u₀, τ₀, ⟨hτ₀, hu₀⟩, ?_⟩
  rw [heuler_tc]
  dsimp only [u₀]
  rw [map_neg]
  congr 1
  let chP : KP.chainComplex U ⟶ KP.chainComplex BU :=
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app KP).hom
  let z := TauCeti.zeroSectionHom ℂ Z.Fiber
  let gBU : KX.chainComplex BU ⟶ KP.chainComplex BU :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj BU).map (TopCat.toSSet.map z) ≫
      KP.chainComplexπ BU
  let gU : KX.chainComplex U ⟶ KP.chainComplex U :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj U).map (TopCat.toSSet.map z) ≫
      KP.chainComplexπ U
  have hch_z : chX ≫ ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj BU).map (TopCat.toSSet.map z) =
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj U).map (TopCat.toSSet.map z) ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app
          (TopCat.toSSet.obj P.fst)).hom :=
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.inv).naturality
      (TopCat.toSSet.map z)).symm
  have hch_π : (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app
        (TopCat.toSSet.obj P.fst)).hom ≫ KP.chainComplexπ BU =
      KP.chainComplexπ U ≫ chP :=
    P.singularChainComplexπ_coefficient_naturality eIso.inv
  have hch : chX ≫ gBU = gU ≫ chP := by
    dsimp only [gBU, gU]
    erw [← Category.assoc, hch_z, Category.assoc, hch_π, ← Category.assoc]
  have h1 : (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op ≫
      (KX.chainComplex BU).linearYonedaObjMap ℤ eIso.hom =
      (KP.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gBU.op := by
    ext m f
    change (((KX.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom
        ((((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op).f m).hom f) =
      (((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gBU.op).f m).hom
        ((((KP.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom f)
    erw [TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply,
      ChainComplex.linearYonedaObjMap_f_hom_apply,
      ChainComplex.linearYonedaObjMap_f_hom_apply,
      TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply]
    exact Category.assoc _ _ _
  have h2 : (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gBU.op ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map chX.op =
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map chP.op ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact congrArg Quiver.Hom.op hch
  have hcoch : (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op ≫ spaceCochULift =
      (pairCochULift P).hom ≫ (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op := by
    change (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op ≫
        ((KX.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
          (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map chX.op) =
      ((KP.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
          (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map chP.op) ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op
    erw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
  have hhom :
      HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op) 2 ≫
        HomologicalComplex.homologyMap spaceCochULift 2 =
      HomologicalComplex.homologyMap (pairCochULift P).hom 2 ≫
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op) 2 :=
    (HomologicalComplex.homologyMap_comp
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op) spaceCochULift 2).symm.trans
      ((congrArg (fun φ => HomologicalComplex.homologyMap φ 2) hcoch).trans
        (HomologicalComplex.homologyMap_comp (pairCochULift P).hom
          ((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op) 2))
  have hev := ConcreteCategory.congr_hom hhom uTC
  have hev' :
      (HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map gU.op) 2).hom
          ((pairCohULift P).hom uTC) =
      (HomologicalComplex.homologyMap spaceCochULift 2).hom
          ((HomologicalComplex.homologyMap
            ((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map gBU.op) 2).hom uTC) :=
    hev.symm
  have heuler_eq_g : ∀ (R0 : ModuleCat.{0} ℤ)
      (g0 : KX.chainComplex R0 ⟶ KP.chainComplex R0)
      (_ : g0 = ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R0).map (TopCat.toSSet.map z) ≫
        KP.chainComplexπ R0),
      TauCeti.eulerClass R0 ℤ R0 ℂ Z.Fiber 2 =
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℤ R0).map g0.op) 2 := by
    intro R0 g0 hg0
    subst hg0
    rw [TauCeti.eulerClass_def]
    change HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex R0 ℤ R0).f 2 ≫
        HomologicalComplex.homologyMap
          (TopCat.singularCochainComplexMap (R := R0) (k := ℤ) (M := R0) z) 2 =
      HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℤ R0).map
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R0).map (TopCat.toSSet.map z) ≫
            KP.chainComplexπ R0).op) 2
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1
  exact (ConcreteCategory.congr_hom (heuler_eq_g U gU rfl) ((pairCohULift P).hom uTC)).trans
    (hev'.trans
      (congrArg (HomologicalComplex.homologyMap spaceCochULift 2).hom
        (ConcreteCategory.congr_hom (heuler_eq_g BU gBU rfl).symm uTC)))

private theorem exists_normalizedComplexLineThomClass
    {M : Type} [TopologicalSpace M] [CompactSpace M] {ι : Type}
    (Z : VectorBundleCore ℂ M ℂ ι) :
    let U := ModuleCat.of ℤ ℤ
    ∃ u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology U ℤ U 2,
      (∃ τ, IsNormalizedComplexLineThomClass Z u τ) ∧
      ∀ τ : (puncturedPair ℂ 1).singularCohomology U ℤ U 2,
        ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ).hom
          ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
            (standardComplexLocalClass ℤ 1)) = 1 →
        IsNormalizedComplexLineThomClass Z u τ := by
  intro U
  obtain ⟨u, τ₀, hu₀, -⟩ := exists_normalizedComplexLineThomClass_euler_neg_tauCeti Z
  refine ⟨u, ⟨τ₀, hu₀⟩, fun τ hτ => ?_⟩
  rw [puncturedComplexOne_normalized_class_unique hτ hu₀.1]
  exact hu₀

private theorem normalizedComplexLineThomClass_euler_eq_firstChern
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] [CompactSpace M]
    {ι : Type} (Z : VectorBundleCore ℂ M ℂ ι) [Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω]
    {u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) 2}
    {τ : (puncturedPair ℂ 1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2}
    (hu : IsNormalizedComplexLineThomClass Z u τ) :
    letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
    (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ℂ Z.Fiber 2).hom u =
      (cochainModelComparison ℤ (TopCat.of M) 2).hom (integralFirstChernClass n M Z.Fiber) := by
  let : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  obtain ⟨u₀, τ₀, hu₀, heuler⟩ := exists_normalizedComplexLineThomClass_euler_neg_tauCeti Z
  have hτ_eq : τ = τ₀ := puncturedComplexOne_normalized_class_unique hu.1 hu₀.1
  have hu_eq : u = u₀ := by
    have hfib : ∀ b : M,
        (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TauCeti.fiberThomPairMap ℂ Z.Fiber b) 2).hom u =
        (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TauCeti.fiberThomPairMap ℂ Z.Fiber b) 2).hom u₀ := by
      intro b
      let j := Z.indexAt b
      have hb : b ∈ Z.baseSet j := Z.mem_baseSet_at b
      have hfac : TauCeti.fiberThomPairMap ℂ Z.Fiber b =
          TauCeti.fiberThomPairOverMap ℂ Z.Fiber hb ≫
            TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
              (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j) := by
        refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
        simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
        erw [TauCeti.fiberThomPairOverMap_fst_apply, TopCat.restrictPreimagePairMap_fst_apply]
        exact TauCeti.fiberThomPairMap_fst_apply ℂ Z.Fiber b x
      rw [hfac, TopPair.singularCohomologyMap_comp_apply,
        TopPair.singularCohomologyMap_comp_apply, hu.2 j, hu₀.2 j, hτ_eq]
    exact (Complex.finrank_real_complex ▸ fun x y =>
      TauCeti.singularCohomology_thomPair_ext (F := ℂ) (E := Z.Fiber)
        (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ) (x := x) (y := y)) u u₀ hfib
  rw [hu_eq, heuler, ← complexLineBundleC1_eq_neg_tauCetiEuler n M Z.Fiber]

/-- A holomorphic line bundle core has an integral Thom class with Euler image the
compared first Chern class. In the core frame at any base point its restriction
pairs to one with the standard complex local class. -/
theorem exists_lineThomClass_normalizedOnFibers
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] [CompactSpace M]
    {ι : Type} (Z : VectorBundleCore ℂ M ℂ ι) [Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω] :
    letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
    let U := ModuleCat.of ℤ ℤ
    ∃ u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology U ℤ U 2,
      (TauCeti.eulerClass U ℤ U ℂ Z.Fiber 2).hom u =
        (cochainModelComparison ℤ (TopCat.of M) 2).hom (integralFirstChernClass n M Z.Fiber) ∧
      ∀ b : M,
        ((puncturedPair ℂ 1).singularKronecker ℤ 2
          (TopPair.singularCohomologyMap
            (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ Z.Fiber b) 2 u)).hom
          ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
            (standardComplexLocalClass ℤ 1)) = 1 := by
  let : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  obtain ⟨u, ⟨τ, hu⟩, -⟩ := exists_normalizedComplexLineThomClass Z
  refine ⟨u, normalizedComplexLineThomClass_euler_eq_firstChern Z hu, fun b => ?_⟩
  let j := Z.indexAt b
  have hb : b ∈ Z.baseSet j := Z.mem_baseSet_at b
  have hfac : TauCeti.fiberThomPairMap ℂ Z.Fiber b =
      TauCeti.fiberThomPairOverMap ℂ Z.Fiber hb ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
          (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j) := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
    erw [TauCeti.fiberThomPairOverMap_fst_apply, TopCat.restrictPreimagePairMap_fst_apply]
    exact TauCeti.fiberThomPairMap_fst_apply ℂ Z.Fiber b x
  have hproj : (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairOverMap ℂ Z.Fiber hb) ≫
      lineThomChartProjection (𝕜 := ℂ) Z j = 𝟙 (puncturedPair ℂ 1) := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    have heval : TopPair.Hom.fst (puncturedOneToComplexPair ℂ) v = v 0 := by
      rw [puncturedOneToComplexPair_def]
      exact TopPair.ofSubsetHom_fst_apply _ _ _
    simp only [lineThomChartProjection, TopPair.Hom.fst_comp, TopCat.comp_app,
      TopPair.Hom.fst_id, TopCat.id_app]
    erw [TopPair.ofSubsetMap_fst_apply, TauCeti.prodThomPairSnd_fst_apply,
      Bundle.Trivialization.thomPairOverIso_hom_fst_apply, TauCeti.fiberThomPairOverMap_fst_apply]
    funext i
    exact (Z.coordChange_self j b hb (TopPair.Hom.fst (puncturedOneToComplexPair ℂ) v)).trans
      (heval.trans (congrArg v (Subsingleton.elim (0 : Fin 1) i)))
  erw [hfac, ← Category.assoc, TopPair.singularCohomologyMap_comp_apply, hu.2 j,
    ← TopPair.singularCohomologyMap_comp_apply, hproj, TopPair.singularCohomologyMap_id]
  exact hu.1

/-- Line-bundle step: the compared integral first Chern class of `Z` lifts to a class in
`H²(T, T ∖ S; ℤ)` that is locally the pullback of the positive generator along the linear
section. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.supported_chern_lift"]
theorem exists_supportedChernLift
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    (a : Fin 6 → ℂ) :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    haveI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    let T := TopCat.of (ComplexPoint X)
    let i := cubicHypersurfaceInclusion F hF hhom
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let D : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let g : Fin 6 → ∀ k : Fin 6, Γ(X.left, D k) := fun j k =>
      i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k)
        (complexChartCoordinate (R := ℂ) k j))
    ∀ (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6)) [Z.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω],
      (∀ j, Z.baseSet j = (Point.overOpen (D j) : Set (ComplexPoint X))) →
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ Point.overOpen (D j) →
        z ∈ Point.overOpen (D k) →
        Z.coordChange j k z = Point.evaluate (D k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) →
      ∃ α : (TopPair.ofSubset (X := T)
          (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
        IsLinearSectionSupportedClass F hF hhom a α ∧
        (TopPair.ofSubset (X := T)
            (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ).singularCohomologyπ
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 α =
          (cochainModelComparison ℤ T 2).hom
            (integralFirstChernClass 4 (ComplexPoint X) Z.Fiber) := by
  intro X T i 𝒜 D g Z hZ hbase hcoord
  let := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
  let S := restrictedLinearSectionZeroLocus F hF hhom a
  let U := ModuleCat.of ℤ ℤ
  let eval (j : Fin 6) (z : ComplexPoint X) :=
    Point.evaluate (D j) (restrictedLinearSection F hF hhom a j) z
  let s (z : ComplexPoint X) : Z.Fiber z := eval (Z.indexAt z) z
  have hchart (j : Fin 6) (z : ComplexPoint X) (hz : z ∈ Point.overOpen (D j)) :
      (Z.localTriv j (Bundle.TotalSpace.mk' ℂ z (s z))).2 = eval j z := by
    have hi : z ∈ Point.overOpen (D (Z.indexAt z)) :=
      hbase (Z.indexAt z) ▸ Z.mem_baseSet_at z
    change Z.coordChange (Z.indexAt z) j z (eval (Z.indexAt z) z) = eval j z
    rw [hcoord (Z.indexAt z) j z hi hz]
    have htransition := restrictedLinearSection_eval_transition F hF hhom a (Z.indexAt z) j z hi hz
    dsimp only at htransition
    exact htransition
  have hcontinuous : Continuous fun z => Bundle.TotalSpace.mk' ℂ z (s z) := by
    apply continuous_iff_continuousAt.2
    intro z
    rw [FiberBundle.continuousAt_section ℂ]
    let j := Z.indexAt z
    have hj : z ∈ Point.overOpen (D j) := hbase j ▸ Z.mem_baseSet_at z
    have hnhds := (Point.isOpen_overOpen (D j)).mem_nhds hj
    have heval : ContinuousOn (eval j) (Point.overOpen (D j)) := by
      apply continuousOn_iff'.2
      intro V hV
      exact ⟨Point.overOpen (D j) ∩ (eval j) ⁻¹' V,
        Point.isOpen_overOpen_inter_preimage (D j) (restrictedLinearSection F hF hhom a j) V hV,
        by
          ext y
          simp only [Set.mem_inter_iff]
          tauto⟩
    apply (heval.continuousAt hnhds).congr_of_eventuallyEq
    filter_upwards [hnhds] with y hy
    exact hchart j y hy
  have hnonzero (z : ComplexPoint X) (hz : z ∉ S) : s z ≠ 0 := by
    intro hs
    apply hz
    intro j
    by_cases hj : z ∈ Point.overOpen (D j)
    · have h := hchart j z hj
      change Z.coordChange (Z.indexAt z) j z (s z) = _ at h
      rw [hs] at h
      exact h.symm.trans (Z.coordChange (Z.indexAt z) j z).map_zero
    · exact dite_eq_right hj
  let : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  let σ := TauCeti.thomPairMapOfNeZero ⟨_, hcontinuous⟩ hnonzero
  obtain ⟨u, ⟨τ₀, hτ₀⟩, hu⟩ := exists_normalizedComplexLineThomClass Z
  let α := (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) σ 2).hom u
  refine ⟨α, ?_, ?_⟩
  · intro τ hτ j f hf Q inc ev
    let W := (Point.overOpen (D j) : Set (ComplexPoint X))
    let sj : C(W, Z.TotalSpace) :=
      ⟨fun y => Bundle.TotalSpace.mk' ℂ y.1 (s y.1), hcontinuous.comp continuous_subtypeVal⟩
    have hj (y : W) : (sj y).proj ∈ Z.baseSet j := (hbase j).symm ▸ y.2
    have hj₀ (y : W) (hy : f y ≠ 0) : (sj y).snd ≠ 0 := by
      intro hs
      apply hy
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk, hf]
      change eval j y.1 = (0 : ℂ)
      refine (hchart j y.1 y.2).symm.trans ?_
      change Z.coordChange (Z.indexAt y.1) j y.1 (s y.1) = 0
      rw [show s y.1 = 0 from hs]
      exact (Z.coordChange (Z.indexAt y.1) j y.1).map_zero
    let r : Q ⟶ TauCeti.thomPairOver ℂ Z.Fiber (Z.baseSet j) :=
      TopPair.ofHom
        (TopCat.ofHom ⟨fun y : W => ⟨sj y, hj y⟩, sj.continuous.subtype_mk _⟩)
        (TopCat.ofHom ⟨fun y : Q.snd =>
          ⟨sj y.1, hj y.1, TauCeti.mem_zeroSectionCompl.2 (hj₀ y.1 y.2)⟩,
          (sj.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
        (by ext; rfl)
    let ρ := TopCat.restrictPreimagePairMap (X := TopCat.of Z.TotalSpace) Z.proj
      (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j)
    have hr (y : W) : TopPair.Hom.fst r y = ⟨sj y, hj y⟩ := rfl
    have hinc : inc ≫ σ = r ≫ ρ := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
      have hi : TopPair.Hom.fst inc y = y.1 := TopPair.ofSubsetMap_fst_apply _ _ _
      simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
      rw [hi, hr y]
      have hσ : TopPair.Hom.fst σ y.1 = sj y :=
        TauCeti.thomPairMapOfNeZero_fst_apply ⟨_, hcontinuous⟩ hnonzero y.1
      have hρ : TopPair.Hom.fst ρ ⟨sj y, hj y⟩ = sj y :=
        TopCat.restrictPreimagePairMap_fst_apply (X := TopCat.of Z.TotalSpace)
          Z.proj (TauCeti.zeroSectionCompl ℂ Z.Fiber) (Z.baseSet j) ⟨sj y, hj y⟩
      exact hσ.trans hρ.symm
    have hev : r ≫ lineThomChartProjection (𝕜 := ℂ) Z j = ev := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
      have he : TopPair.Hom.fst ev y = f y := TopPair.ofSubsetMap_fst_apply _ _ _
      simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
      rw [hr y, he]
      simp only [lineThomChartProjection, TopPair.Hom.fst_comp]
      erw [TopPair.ofSubsetMap_fst_apply, TauCeti.prodThomPairSnd_fst_apply,
        Bundle.Trivialization.thomPairOverIso_hom_fst_apply]
      funext k
      change (Z.localTriv j (sj y)).2 = f y k
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
      exact (hchart j y.1 y.2).trans (hf y).symm
    change (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) inc 2).hom
        ((TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) σ 2).hom u) =
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) ev 2).hom τ
    rw [← TopPair.singularCohomologyMap_comp_apply, hinc,
      TopPair.singularCohomologyMap_comp_apply, (hu τ hτ).2 j,
      ← TopPair.singularCohomologyMap_comp_apply, hev]
  · exact (ConcreteCategory.congr_hom
      (TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero
        (R := U) (k := ℤ) (M := U) ℂ Z.Fiber hcontinuous hnonzero 2) u).symm.trans
      (normalizedComplexLineThomClass_euler_eq_firstChern Z hτ₀)


/-- Cap transport step: given an open neighbourhood `W` of `S` in `T` with `S` closed and the
inclusion `S → W` a homotopy equivalence, excision and cap naturality move the relative cap
product over `(T, T ∖ S)` to `(W, W ∖ S)`, and the homotopy equivalence descends it to `H₆(S)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.supported_class_cap.factorization.cap_transport"]
private theorem supportedClassCap_cap_transport
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    (a : Fin 6 → ℂ)
    (hH : ∃ v : Fin 6 → ℂ, v ≠ 0 ∧ MvPolynomial.eval v F = 0 ∧ ∑ j, a j * v j ≠ 0) :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let T := TopCat.of (ComplexPoint X)
    let ι : TopCat.of (restrictedLinearSectionZeroLocus F hF hhom a) ⟶ T :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let P : TopPair := TopPair.ofSubset (X := T) (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
    let U := ModuleCat.of ℤ ℤ
    ∀ (W : Set (ComplexPoint X))
      (hSW : restrictedLinearSectionZeroLocus F hF hhom a ⊆ W), IsOpen W →
      IsClosed (restrictedLinearSectionZeroLocus F hF hhom a) →
      ∀ φ : ContinuousMap.HomotopyEquiv ↥(restrictedLinearSectionZeroLocus F hF hhom a) ↥W,
        φ.toFun = ContinuousMap.inclusion hSW →
      ∀ (cT : Homology ℤ T (2 * 4)) (α : P.singularCohomology U ℤ U 2),
        ∃ c, P.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl α
          (P.singularHomologyπ U 8 cT) = homologyMap ℤ (2 * 3) ι c := by
  intro X T ι P U W hSW hWopen hSclosed φ hφ cT α
  let PW : TopPair := TopPair.interPair (X := T) W (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
  let e : PW ⟶ P := TopPair.excisionMap (X := T) W (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
  haveI : CategoryTheory.IsIso (PW.singularHomologyMap e U 8) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset U hWopen hSclosed hSW 8
  have hnat := TopPair.singularCap_naturality e ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl α
  have hmain := ConcreteCategory.congr_hom hnat
    ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))
  simp only [CategoryTheory.ConcreteCategory.comp_apply] at hmain
  have hinv := ConcreteCategory.congr_hom
    (CategoryTheory.IsIso.inv_hom_id (PW.singularHomologyMap e U 8)) (P.singularHomologyπ U 8 cT)
  simp only [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at hinv
  rw [hinv] at hmain
  refine ⟨(φ.singularHomologyIso U 6).inv.hom (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
    ((TopPair.singularCohomologyMap e 2).hom α)
    ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))), ?_⟩
  rw [← hmain]
  have hι : ι = TopCat.ofHom (ContinuousMap.inclusion hSW) ≫ TopPair.Hom.fst e :=
    TopCat.ext fun _ => rfl
  have hiso := ConcreteCategory.congr_hom (CategoryTheory.Iso.inv_hom_id (φ.singularHomologyIso U 6))
    (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
      ((TopPair.singularCohomologyMap e 2).hom α)
      ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT)))
  simp only [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, hφ] at hiso
  have hiso2 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
        (TopCat.ofHom (ContinuousMap.inclusion hSW))).hom
      ((φ.singularHomologyIso U 6).inv.hom (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
        ((TopPair.singularCohomologyMap e 2).hom α)
        ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))))
      = PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
        ((TopPair.singularCohomologyMap e 2).hom α)
        ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT)) := by
    exact hiso
  have hmap : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map ι)
      = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
          (TopCat.ofHom (ContinuousMap.inclusion hSW))) ≫
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
          (TopPair.Hom.fst e)) := by
    rw [hι]; exact CategoryTheory.Functor.map_comp _ _ _
  have h2 := ConcreteCategory.congr_hom hmap
    ((φ.singularHomologyIso U 6).inv.hom (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
      ((TopPair.singularCohomologyMap e 2).hom α)
      ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))))
  have h2' : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map ι).hom
      ((φ.singularHomologyIso U 6).inv.hom (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
        ((TopPair.singularCohomologyMap e 2).hom α)
        ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))))
      = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
          (TopPair.Hom.fst e)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
          (TopCat.ofHom (ContinuousMap.inclusion hSW))).hom
          ((φ.singularHomologyIso U 6).inv.hom (PW.singularCap ℤ (λ_ U).inv (λ_ U).hom 2 6 8 rfl
            ((TopPair.singularCohomologyMap e 2).hom α)
            ((CategoryTheory.inv (PW.singularHomologyMap e U 8)).hom (P.singularHomologyπ U 8 cT))))) := by
    exact h2
  exact (congrArg (fun y => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 6).obj U).map
    (TopPair.Hom.fst e)).hom y) hiso2.symm).trans h2'.symm


/-- Local cohomology step: on a ball chart around a regular point of the divisor, the
restriction of a supported class is `m` times the pullback of the positive generator along
the first chart coordinate. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.supported_class_cap.local_multiplicity.alpha_smul"]
private theorem supportedClassCap_localMultiplicity_alpha_smul
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    (a : Fin 6 → ℂ)
    (hH : ∃ v : Fin 6 → ℂ, v ≠ 0 ∧ MvPolynomial.eval v F = 0 ∧ ∑ j, a j * v j ≠ 0) :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let T := TopCat.of (ComplexPoint X)
    let ι : TopCat.of (restrictedLinearSectionZeroLocus F hF hhom a) ⟶ T :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let P : TopPair := TopPair.ofSubset (X := T) (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
    let U := ModuleCat.of ℤ ℤ
    ∀ α : P.singularCohomology U ℤ U 2, IsLinearSectionSupportedClass F hF hhom a α →
    ∀ τ : (puncturedPair ℂ 1).singularCohomology U ℤ U 2,
      ((puncturedPair ℂ 1).singularKronecker ℤ 2 τ).hom
          ((relativeHomologyTauCetiIso ℤ (puncturedPair ℂ 1) 2).hom
            (standardComplexLocalClass ℤ 1)) = 1 →
    ∀ (z : restrictedLinearSectionZeroLocus F hF hhom a)
      (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) →
      ∀ hzφ : z.1 ∈ φ.source,
      ∀ (j : Fin 6) (m : ℕ) (u : ComplexPoint X → ℂ),
        (hD : ∀ y ∈ φ.source, y ∈ Point.overOpen
          ((cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j))) →
        (hu : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω u φ.source) →
        (hu0 : ∀ y ∈ φ.source, u y ≠ 0) →
        (hsec : ∀ y ∈ φ.source, Point.evaluate _
          (restrictedLinearSection F hF hhom a j) y = u y * (φ y 0) ^ m) →
      ∀ (r : ℝ) (hrpos : 0 < r) (hm : m ≠ 0),
        (hrball : Metric.ball (φ z.1) r ⊆ φ.target) →
      let W' : Set (ComplexPoint X) := φ.symm '' Metric.ball (φ z.1) r
      let PW' : TopPair := TopPair.interPair (X := T) W'
        (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
      let inc : PW' ⟶ P := TopPair.excisionMap (X := T) W'
        (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ
      let coord : PW' ⟶ puncturedPair ℂ 1 :=
        TopPair.ofSubsetMap
          (TopCat.ofHom ⟨fun y : ↥W' => (fun _ : Fin 1 => φ y.1 0),
            continuous_pi fun _ => (continuous_apply 0).comp
              (continuousOn_iff_continuous_restrict.1
                (φ.continuousOn.mono
                  (Set.image_subset_iff.2 fun v hv => φ.symm.map_source (hrball hv))))⟩)
          (by
            intro y hy
            have hySrc : y.1 ∈ φ.source := by
              obtain ⟨v, hv, hveq⟩ := y.2
              rw [← hveq]
              exact φ.symm.map_source (hrball hv)
            show (fun _ : Fin 1 => φ y.1 0) ≠ 0
            intro hzero
            have hw0 : φ y.1 0 = 0 := congrFun hzero 0
            have heval : Point.evaluate _
                (restrictedLinearSection F hF hhom a j) y.1 = 0 := by
              rw [hsec y.1 hySrc, hw0, zero_pow hm, mul_zero]
            have hyS : y.1 ∈ restrictedLinearSectionZeroLocus F hF hhom a := by
              intro k
              by_cases hyk : y.1 ∈ Point.overOpen
                  ((cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
                    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                      (MvPolynomial.X k))
              · have htr := restrictedLinearSection_eval_transition F hF hhom a j k y.1
                  (hD y.1 hySrc) hyk
                dsimp only at htr
                rw [heval, mul_zero] at htr
                exact htr.symm
              · dsimp only [AlgebraicGeometry.Point.evaluate]
                exact dif_neg hyk
            exact hy hyS)
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) inc 2).hom α =
        (m : ℤ) • (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) coord 2).hom τ := by
  intro X T ι P U α hα τ hτ z φ hφ hzφ j m u hD hu hu0 hsec r hrpos hm hrball W' PW' inc coord
  let := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let S := restrictedLinearSectionZeroLocus F hF hhom a
  let D : X.left.Opens :=
    (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)
  let eval : ComplexPoint X → ℂ :=
    Point.evaluate D (restrictedLinearSection F hF hhom a j)
  have hevalCont : ContinuousOn eval (Point.overOpen D) := by
    apply continuousOn_iff'.2
    intro V hV
    exact ⟨Point.overOpen D ∩ eval ⁻¹' V,
      Point.isOpen_overOpen_inter_preimage D (restrictedLinearSection F hF hhom a j) V hV,
      by ext y; simp only [Set.mem_inter_iff]; tauto⟩
  let fD : C(↥(Point.overOpen D : Set (ComplexPoint X)), Fin 1 → ℂ) :=
    ⟨fun y _ => eval y.1, continuous_pi fun _ => continuousOn_iff_continuous_domRestrict.1 hevalCont⟩
  have hαQ := hα τ hτ j fD (fun _ => rfl)
  dsimp only at hαQ
  have hW'Src : W' ⊆ φ.source :=
    Set.image_subset_iff.2 fun v hv => φ.symm.map_source (hrball hv)
  have hW'D : W' ⊆ (Point.overOpen D : Set (ComplexPoint X)) := fun y hy => hD y (hW'Src hy)
  have hphiCont : Continuous fun y : ↥W' => φ y.1 :=
    continuousOn_iff_continuous_domRestrict.1 (φ.continuousOn.mono hW'Src)
  have hW'_not_mem_S_to_ne : ∀ y : ↥W', y.1 ∉ S → φ y.1 0 ≠ 0 := by
    intro y hy hw0
    have heval0 : eval y.1 = 0 := by
      dsimp only [eval]
      rw [hsec y.1 (hW'Src y.2), hw0, zero_pow hm, mul_zero]
    apply hy
    intro k
    by_cases hyk : y.1 ∈ Point.overOpen
        ((cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X k))
    · have htr := restrictedLinearSection_eval_transition F hF hhom a j k y.1
        (hW'D y.2) hyk
      dsimp only at htr
      rw [show Point.evaluate D (restrictedLinearSection F hF hhom a j) y.1 = 0 from heval0,
        mul_zero] at htr
      exact htr.symm
    · dsimp only [AlgebraicGeometry.Point.evaluate]
      exact dite_eq_right hyk
  let Q := TopPair.ofSubset
    (X := TopCat.of ↥(Point.overOpen D : Set (ComplexPoint X))) {y | fD y ≠ 0}
  let incQ : Q ⟶ P :=
    TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.subtypeVal (Point.overOpen D))) (fun y hy hS => hy (by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hS j))
  let evQ : Q ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap (TopCat.ofHom fD) (fun _ hy => hy)
  have hfW'_ne : ∀ (c : ℂ), c ≠ 0 → ∀ y : ↥W', y.1 ∉ S → (fun _ : Fin 1 => c * φ y.1 0 ^ m) ≠ 0 :=
    fun c hc y hy h0 =>
      mul_ne_zero hc (pow_ne_zero m (hW'_not_mem_S_to_ne y hy)) (congrFun h0 0)
  let jW' : PW' ⟶ Q :=
    TopPair.ofSubsetMap
      (TopCat.ofHom ⟨fun y : ↥W' => ⟨y.1, hW'D y.2⟩, continuous_subtypeVal.subtype_mk _⟩)
      (fun y hy => by
        show (fun _ : Fin 1 => eval y.1) ≠ 0
        have heq : eval y.1 = u y.1 * φ y.1 0 ^ m := hsec y.1 (hW'Src y.2)
        intro h0
        exact hfW'_ne (u y.1) (hu0 y.1 (hW'Src y.2)) y hy (by
          funext i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact heq ▸ congrFun h0 0))
  have hjinc : jW' ≫ incQ = inc := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
    have h1 : (TopPair.Hom.fst jW') y = ⟨y.1, hW'D y.2⟩ := by
      dsimp only [jW']; erw [TopPair.ofSubsetMap_fst]; rfl
    have h2 : (TopPair.Hom.fst incQ) ⟨y.1, hW'D y.2⟩ = y.1 := by
      dsimp only [incQ]; erw [TopPair.ofSubsetMap_fst]; rfl
    have h3 : (TopPair.Hom.fst inc) y = y.1 :=
      TopPair.excisionMap_fst_apply (X := T) W' (restrictedLinearSectionZeroLocus F hF hhom a)ᶜ y
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, h1, h2, h3]
  let fW'0 : TopCat.of ↥W' ⟶ TopCat.of (Fin 1 → ℂ) :=
    TopCat.ofHom ⟨fun y : ↥W' => fun _ : Fin 1 => u y.1 * φ y.1 0 ^ m,
      continuous_pi fun _ =>
        (continuousOn_iff_continuous_domRestrict.1 (hu.continuousOn.mono hW'Src)).mul
          (((continuous_apply 0).comp hphiCont).pow m)⟩
  let fW' : PW' ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap fW'0 (fun y hy => hfW'_ne (u y.1) (hu0 y.1 (hW'Src y.2)) y hy)
  have hfev : jW' ≫ evQ = fW' := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
    have h1 : (TopPair.Hom.fst jW') y = ⟨y.1, hW'D y.2⟩ := by
      dsimp only [jW']; erw [TopPair.ofSubsetMap_fst]; rfl
    have h2 : (TopPair.Hom.fst evQ) ⟨y.1, hW'D y.2⟩ = fD ⟨y.1, hW'D y.2⟩ := by
      dsimp only [evQ]; erw [TopPair.ofSubsetMap_fst]; rfl
    have h3 : (TopPair.Hom.fst fW') y = fW'0 y := by
      dsimp only [fW']; erw [TopPair.ofSubsetMap_fst]; rfl
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, h1, h2, h3]
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hsec y.1 (hW'Src y.2)
  have hαW' : (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) inc 2).hom α =
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) fW' 2).hom τ := by
    rw [← hjinc, ← hfev, TopPair.singularCohomologyMap_comp_apply,
      TopPair.singularCohomologyMap_comp_apply, hαQ]
  let gW'0 : TopCat.of ↥W' ⟶ TopCat.of (Fin 1 → ℂ) :=
    TopCat.ofHom ⟨fun y : ↥W' => fun _ : Fin 1 => u z.1 * φ y.1 0 ^ m,
      continuous_pi fun _ => continuous_const.mul
        (((continuous_apply 0).comp hphiCont).pow m)⟩
  let gW' : PW' ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap gW'0 (fun y hy => hfW'_ne (u z.1) (hu0 z.1 hzφ) y hy)
  have hgamma_ball : ∀ (p : unitInterval × ↥W'),
      (1 - (p.1 : ℝ)) • φ p.2.1 + (p.1 : ℝ) • φ z.1 ∈ Metric.ball (φ z.1) r := by
    intro ⟨t, y⟩
    obtain ⟨v, hv, hveq⟩ := y.2
    have hφy : φ y.1 ∈ Metric.ball (φ z.1) r := by
      rw [← hveq, φ.right_inv (hrball hv)]
      exact hv
    exact convex_ball (φ z.1) r hφy (Metric.mem_ball_self hrpos)
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel (1 : ℝ) (t : ℝ))
  have hgamma_cont : Continuous fun p : unitInterval × ↥W' =>
      φ.symm ((1 - (p.1 : ℝ)) • φ p.2.1 + (p.1 : ℝ) • φ z.1) :=
    φ.symm.continuousOn.comp_continuous
      (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (hphiCont.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const))
      (fun p => hrball (hgamma_ball p))
  have hu_gamma_cont : Continuous fun p : unitInterval × ↥W' =>
      u (φ.symm ((1 - (p.1 : ℝ)) • φ p.2.1 + (p.1 : ℝ) • φ z.1)) :=
    hu.continuousOn.comp_continuous hgamma_cont (fun p => φ.symm.map_source (hrball (hgamma_ball p)))
  let H1_base : fW'0.hom.Homotopy gW'0.hom :=
    { toFun := fun p _ =>
        u (φ.symm ((1 - (p.1 : ℝ)) • φ p.2.1 + (p.1 : ℝ) • φ z.1)) * φ p.2.1 0 ^ m
      continuous_toFun := continuous_pi fun _ =>
        hu_gamma_cont.mul ((((continuous_apply 0).comp hphiCont).comp continuous_snd).pow m)
      map_zero_left := fun y => by
        funext i
        simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
          φ.left_inv (hW'Src y.2)]
        rfl
      map_one_left := fun y => by
        funext i
        simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
          φ.left_inv hzφ]
        rfl }
  have hH1 : TopPair.Homotopy fW' gW' :=
    TopPair.ofSubsetHomotopy H1_base (fun t y hy =>
      hfW'_ne _ (hu0 _ (φ.symm.map_source (hrball (hgamma_ball (t, y))))) y hy)
  have hfW'_eq_gW' :
      TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) fW' 2 =
        TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) gW' 2 :=
    TopPair.Homotopy.congr_singularCohomologyMap hH1 U ℤ U 2
  let powM : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap
      (TopCat.ofHom ⟨fun w : Fin 1 → ℂ => fun _ : Fin 1 => w 0 ^ m,
        continuous_pi fun _ => (continuous_apply 0).pow m⟩)
      (fun w hw h0 => hw (by
        funext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        exact (pow_eq_zero_iff hm).1 (congrFun h0 0)))
  let mulC0 : TopCat.of (Fin 1 → ℂ) ⟶ TopCat.of (Fin 1 → ℂ) :=
    TopCat.ofHom ⟨fun w : Fin 1 → ℂ => fun _ : Fin 1 => u z.1 * w 0,
      continuous_pi fun _ => continuous_const.mul (continuous_apply 0)⟩
  let mulC : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap mulC0
      (fun w hw h0 => hw (by
        funext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        exact (mul_eq_zero.1 (congrFun h0 0)).resolve_left (hu0 z.1 hzφ)))
  have hgW'_fac : gW' = coord ≫ powM ≫ mulC := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst]
    rfl
  let id0 : TopCat.of (Fin 1 → ℂ) ⟶ TopCat.of (Fin 1 → ℂ) :=
    TopCat.ofHom (ContinuousMap.id (Fin 1 → ℂ))
  let idP : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetMap id0 (fun _ hw => hw)
  have hidP : idP = 𝟙 (puncturedPair ℂ 1) := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y => ?_)
    rw [TopPair.Hom.fst_id]
    erw [TopPair.ofSubsetMap_fst]
    rfl
  let H2_base : mulC0.hom.Homotopy id0.hom :=
    { toFun := fun p _ =>
        Complex.exp ((1 - ((p.1 : ℝ) : ℂ)) * Complex.log (u z.1)) * p.2 0
      continuous_toFun := continuous_pi fun _ =>
        (Complex.continuous_exp.comp
          ((continuous_const.sub
            (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst))).mul
            continuous_const)).mul ((continuous_apply 0).comp continuous_snd)
      map_zero_left := fun w => by
        funext i
        simp only [Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul,
          Complex.exp_log (hu0 z.1 hzφ)]
        rfl
      map_one_left := fun w => by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul,
          Complex.exp_zero, one_mul]
        rfl }
  have hH2 : TopPair.Homotopy mulC idP :=
    TopPair.ofSubsetHomotopy
      (B := ({0}ᶜ : Set (TopCat.of (Fin 1 → ℂ))))
      (B' := ({0}ᶜ : Set (TopCat.of (Fin 1 → ℂ)))) H2_base (fun _ w hw h0 => hw (by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact (mul_eq_zero.1 (congrFun h0 0)).resolve_left (Complex.exp_ne_zero _)))
  have hmulC_eq :
      TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) mulC 2 =
        TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) (𝟙 (puncturedPair ℂ 1)) 2 := by
    rw [← hidP]
    exact TopPair.Homotopy.congr_singularCohomologyMap hH2 U ℤ U 2
  have hpowM_τ :
      (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) powM 2).hom τ = (m : ℤ) • τ := by
    let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let eIso : BU ≅ U := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let Pℂ : TopPair.{0} := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
    let powℂ : Pℂ ⟶ Pℂ :=
      TopPair.ofSubsetMap (TopCat.ofHom ⟨(· ^ m), continuous_pow m⟩)
        (fun _ hz => pow_ne_zero m hz)
    have hpowℂ_BU : ∀ β : Pℂ.singularCohomology BU ℤ BU 2,
        (TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU) powℂ 2).hom β =
          (m : ℤ) • β := by
      have hP : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)),
          ∀ β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _ L BU 2,
            (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _ L BU _ _ powℂ 2).hom
              β = (m : ℤ) • β := by
        have hPre :
            ∀ β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Pℂ BU ℤ _
                Linear.preadditiveIntLinear BU 2,
              (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
                  Linear.preadditiveIntLinear BU _ _ powℂ 2).hom β = (m : ℤ) • β := by
          intro β
          let ωClass := Complex.orientation.localCohomologyClass Complex.finrank_real_complex
          have hmem : β ∈ Submodule.span ℤ {ωClass} := by
            rw [Complex.orientation.span_localCohomologyClass Complex.finrank_real_complex]
            trivial
          obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hmem
          rw [LinearMap.map_smul, TauCeti.singularCohomologyMap_pow_localCohomologyClass m,
            smul_comm]
        intro L
        have hEq : Linear.preadditiveIntLinear = L := by
          cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
          cases L
          congr
          funext A B
          exact Subsingleton.elim _ _
        exact hEq ▸ hPre
      exact hP ModuleCat.Algebra.instLinear
    let K := TopPair.toSSetPair.obj Pℂ
    let ch : K.chainComplex U ≅ K.chainComplex BU :=
      ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eIso.symm).app K
    let vA : (K.chainComplex BU).linearYonedaObj ℤ BU ≅
        (K.chainComplex BU).linearYonedaObj ℤ U :=
      { hom := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom
        inv := (K.chainComplex BU).linearYonedaObjMap ℤ eIso.inv
        hom_inv_id := by
          rw [← ChainComplex.linearYonedaObjMap_comp, eIso.hom_inv_id,
            ChainComplex.linearYonedaObjMap_id]
        inv_hom_id := by
          rw [← ChainComplex.linearYonedaObjMap_comp, eIso.inv_hom_id,
            ChainComplex.linearYonedaObjMap_id] }
    let vB : (K.chainComplex BU).linearYonedaObj ℤ U ≅ (K.chainComplex U).linearYonedaObj ℤ U :=
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).mapIso ch.op
    let pairCohULift : Pℂ.singularCohomology BU ℤ BU 2 ≅ Pℂ.singularCohomology U ℤ U 2 :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso (vA ≪≫ vB)
    have hnat : pairCohULift.hom ≫
          TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) powℂ 2 =
        TopPair.singularCohomologyMap (R := BU) (k := ℤ) (M := BU) powℂ 2 ≫
          pairCohULift.hom := by
      let fp : K ⟶ K := TopPair.toSSetPair.map powℂ
      have hnat_ch : SSetPair.chainComplexMap fp U ≫ ch.hom =
          ch.hom ≫ SSetPair.chainComplexMap fp BU :=
        ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.inv).naturality fp
      let H2 := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2
      have hco : (vA.hom ≫ vB.hom) ≫
            (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map
              (SSetPair.chainComplexMap fp U).op =
          (TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map
              (SSetPair.chainComplexMap fp BU).op ≫
            (vA.hom ≫ vB.hom) := by
        let F_U : (ChainComplex (ModuleCat.{0} ℤ) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
          TauCeti.ChainComplex.linearYonedaFunctor ℤ U
        let F_BU : (ChainComplex (ModuleCat.{0} ℤ) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
          TauCeti.ChainComplex.linearYonedaFunctor ℤ BU
        let φU : K.chainComplex U ⟶ K.chainComplex U := SSetPair.chainComplexMap fp U
        let φBU : K.chainComplex BU ⟶ K.chainComplex BU := SSetPair.chainComplexMap fp BU
        have hstep1 : F_U.map ch.hom.op ≫ F_U.map φU.op = F_U.map φBU.op ≫ F_U.map ch.hom.op := by
          rw [← F_U.map_comp, ← op_comp, hnat_ch, op_comp, F_U.map_comp]
        have hstep2 : F_BU.map φBU.op ≫ (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom =
            (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫ F_U.map φBU.op := by
          ext m g
          change (((K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom
              ((((TauCeti.ChainComplex.linearYonedaFunctor ℤ BU).map φBU.op).f m).hom g) =
            (((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map φBU.op).f m).hom
              ((((K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom).f m).hom g)
          erw [TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply,
            ChainComplex.linearYonedaObjMap_f_hom_apply,
            ChainComplex.linearYonedaObjMap_f_hom_apply,
            TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply]
          exact Category.assoc _ _ _
        have h1 : (vA.hom ≫ vB.hom) ≫ F_U.map φU.op =
            (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
              (F_U.map ch.hom.op ≫ F_U.map φU.op) := Category.assoc _ _ _
        have h2 : (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
              (F_U.map ch.hom.op ≫ F_U.map φU.op) =
            (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
              (F_U.map φBU.op ≫ F_U.map ch.hom.op) :=
          congrArg (fun f => (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫ f) hstep1
        have h3 : (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫
              (F_U.map φBU.op ≫ F_U.map ch.hom.op) =
            ((K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫ F_U.map φBU.op) ≫
              F_U.map ch.hom.op := (Category.assoc _ _ _).symm
        have h4 : ((K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom ≫ F_U.map φBU.op) ≫
              F_U.map ch.hom.op =
            (F_BU.map φBU.op ≫ (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom) ≫
              F_U.map ch.hom.op :=
          congrArg (fun f => f ≫ F_U.map ch.hom.op) hstep2.symm
        have h5 : (F_BU.map φBU.op ≫ (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom) ≫
              F_U.map ch.hom.op =
            F_BU.map φBU.op ≫ (vA.hom ≫ vB.hom) := Category.assoc _ _ _
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
      exact (H2.map_comp _ _).symm.trans ((congrArg H2.map hco).trans (H2.map_comp _ _))
    have hpowℂ_U : ∀ β : Pℂ.singularCohomology U ℤ U 2,
        (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) powℂ 2).hom β =
          (m : ℤ) • β := by
      intro β
      have h1 := ConcreteCategory.congr_hom hnat (pairCohULift.inv.hom β)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
      have hinv : pairCohULift.hom.hom (pairCohULift.inv.hom β) = β :=
        ConcreteCategory.congr_hom pairCohULift.inv_hom_id β
      rw [hinv, hpowℂ_BU] at h1
      have hsmul : pairCohULift.hom.hom ((m : ℤ) • pairCohULift.inv.hom β) =
          (m : ℤ) • pairCohULift.hom.hom (pairCohULift.inv.hom β) := by simp
      rw [hsmul, hinv] at h1
      exact h1
    let invPair : Pℂ ⟶ puncturedPair ℂ 1 :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun (c : ℂ) (_ : Fin 1) => c, continuous_pi fun _ => continuous_id⟩)
        (fun c hc h => hc (congrFun (show (fun _ : Fin 1 => c) = 0 from h) 0))
    have hcomp_id : (puncturedOneToComplexPair ℂ) ≫ invPair = 𝟙 (puncturedPair ℂ 1) := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [puncturedOneToComplexPair_def]
      rfl
    have hpowM_fac : powM = (puncturedOneToComplexPair ℂ) ≫ powℂ ≫ invPair := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, puncturedOneToComplexPair_def]
      erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      rfl
    rw [hpowM_fac, TopPair.singularCohomologyMap_comp_apply,
      TopPair.singularCohomologyMap_comp_apply, hpowℂ_U]
    have hsmul : ∀ x : Pℂ.singularCohomology U ℤ U 2,
        (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
          (puncturedOneToComplexPair ℂ) 2).hom ((m : ℤ) • x) =
        (m : ℤ) • (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
          (puncturedOneToComplexPair ℂ) 2).hom x := by
      intro x
      simp
    have hcomp_app : (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U)
          (puncturedOneToComplexPair ℂ) 2).hom
          ((TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) invPair 2).hom τ) = τ := by
      rw [← TopPair.singularCohomologyMap_comp_apply, hcomp_id,
        TopPair.singularCohomologyMap_id]
      rfl
    rw [hsmul, hcomp_app]
  rw [hαW', hfW'_eq_gW', hgW'_fac, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, hmulC_eq, TopPair.singularCohomologyMap_id]
  change (TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) coord 2).hom
      ((TopPair.singularCohomologyMap (R := U) (k := ℤ) (M := U) powM 2).hom τ) = _
  rw [hpowM_τ]
  simp


end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.coordinate_specialization.bulk_series_coefficient_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient.api
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The graded sign endomorphism fixes any homogeneous element of degree `w` when the negation
predicate is false at `w`. -/
theorem gradedSign_of_zero {W : Type*} [DecidableEq W] {F : W → Type*}
    {inst : ∀ w, AddCommGroup (F w)}
    (P : W → Prop) [DecidablePred P] {w : W} (hP : ¬ P w) (u : F w) :
    @gradedSign W _ F inst P _ (@DirectSum.of W F (fun w => (inst w).toAddCommMonoid) _ w u) =
      @DirectSum.of W F (fun w => (inst w).toAddCommMonoid) _ w u := by
  let : ∀ w, AddCommGroup (F w) := inst
  unfold gradedSign
  rw [DirectSum.map_of]
  simp [hP]

/-- On a signed series ring, coefficient extraction followed by a `ℂ`-linear functional is additive,
kills zero, and pulls out left multiplication by central complex scalars. -/
theorem signedSeriesCoefficient_linear
    {R : Type} [CommRing R] [Algebra ℂ R]
    (L : ℕ) (deg : Fin (L + 1) → ℕ)
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
    (hParity : ∀ i : Fin (L + 1), ((2 - (deg i : ℤ) : ℤ) : ZMod 2) = (deg i : ZMod 2))
    (D₀ : type_of% (HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces
      (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2)) hEven hParity))
    (hD : D₀ = HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces
      (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2)) hEven hParity)
    (hcar : (D₀.1 : Type) = ((HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces
      (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2)) hEven hParity).1 : Type))
    (ev₀ : R →ₗ[ℂ] ℂ)
    (coeff₀ : D₀.1 → ℤ → {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1} → ℂ)
    (hcoeff₀ : ∀ f v I,
      coeff₀ f v I = ev₀ (signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces
        (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2)) hEven hParity
        (cast hcar f) v I)) :
    let sc₀ : ℂ →+* D₀.1 := D₀.2.1.1.comp (algebraMap ℂ R)
    (∀ f g v I, coeff₀ (f + g) v I = coeff₀ f v I + coeff₀ g v I) ∧
    (∀ v I, coeff₀ 0 v I = 0) ∧
    (∀ z f v I, coeff₀ (sc₀ z * f) v I = z * coeff₀ f v I) := by
  intro sc₀
  subst hD
  let d : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  let D := HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let Index := {I : Fin (L + 1) →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}
  let family : ℤ → Type := fun v => ∀ I : Index, pieces (v - Finsupp.weight d I.1)
  let F := HodgeAtoms.signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let : ∀ v, AddCommGroup (family v) := fun _ => Pi.addCommGroup
  let completion :=
    gradedCompletionIdentification_coefficientRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let : DirectSum.GRing family := completion.choose
  let : Ring (DirectSum ℤ family) := DirectSum.ring family
  let scalars := completion.choose_spec.2.1
  let sc' : ℂ →+* DirectSum ℤ family := scalars.choose.comp (algebraMap ℂ R)
  let zeroIndex : Index := ⟨0, by intro j _; simp⟩
  have hscalar_mem : ∀ z : ℂ, algebraMap ℂ R z ∈ pieces 0 := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (pieces 0) z (SetLike.one_mem_graded (A := pieces))
  have hscalar_of : ∀ z : ℂ,
      sc' z = DirectSum.of family 0 (Pi.single zeroIndex
        ⟨algebraMap ℂ R z, by simpa [zeroIndex] using hscalar_mem z⟩) := by
    intro z
    exact scalars.choose_spec.1 0 ⟨algebraMap ℂ R z, hscalar_mem z⟩
  have hadd : ∀ (f g : DirectSum ℤ family) (v : ℤ) (I : Index),
      ((f + g) v I : pieces _).1 = (f v I : pieces _).1 + (g v I : pieces _).1 := by
    intro f g v I
    rw [DirectSum.add_apply, Pi.add_apply]
    rfl
  have hzero : ∀ (v : ℤ) (I : Index),
      (((0 : DirectSum ℤ family) v I : pieces _).1 : R) = 0 := by
    intro v I
    rw [DirectSum.zero_apply, Pi.zero_apply]
    rfl
  have hsmul : ∀ (z : ℂ) (f : DirectSum ℤ family) (v : ℤ) (I : Index),
      (((sc' z * f) v I : pieces _).1 : R) = z • ((f v I : pieces _).1 : R) := by
    intro z f
    induction f using DirectSum.induction_on with
    | zero =>
      intro v I
      rw [mul_zero, hzero, smul_zero]
    | add f₁ f₂ ih₁ ih₂ =>
      intro v I
      rw [mul_add, hadd, ih₁, ih₂, hadd, smul_add]
    | of n b =>
      intro v I
      let u : family 0 := Pi.single zeroIndex
        ⟨algebraMap ℂ R z, by simpa [zeroIndex] using hscalar_mem z⟩
      have hmul_eq : sc' z * DirectSum.of family n b =
          DirectSum.of family (0 + n) (F.2.2.2.2.2 0 n u b) := by
        rw [hscalar_of z, DirectSum.of_mul_of]
        exact congrArg (DirectSum.of family (0 + n)) (completion.choose_spec.1 0 n u b)
      rw [hmul_eq]
      by_cases hn : n = v
      · subst hn
        have h0n : (0 : ℤ) + n = n := zero_add n
        have hlhs : ((DirectSum.of family (0 + n) (F.2.2.2.2.2 0 n u b) n I : pieces _).1 : R) =
            ((F.2.2.2.2.2 0 n u b I : pieces _).1 : R) := by
          have hcast : ∀ (m : ℤ) (hm : m = n) (a : family m),
              ((DirectSum.of family m a n I : pieces _).1 : R) = ((a I : pieces _).1 : R) := by
            rintro m rfl a
            rw [DirectSum.of_eq_same]
          exact hcast (0 + n) h0n (F.2.2.2.2.2 0 n u b)
        have hrhs : ((DirectSum.of family n b n I : pieces _).1 : R) =
            ((b I : pieces _).1 : R) := by
          rw [DirectSum.of_eq_same]
        rw [hlhs, hrhs, Algebra.smul_def]
        dsimp only [F, signedCoefficientFamily]
        refine (map_sum (pieces _).subtype _ _).trans ?_
        have h0mem : (0 : Fin (L + 1) →₀ ℕ) ∈ Finset.Iic I.1 :=
          Finset.mem_Iic.mpr zero_le
        rw [Finset.sum_eq_single ⟨0, h0mem⟩]
        · simp only [Submodule.coe_subtype, u, zeroIndex,
            Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_mul, ite_self,
            Finset.sum_const_zero, pow_zero, one_smul, Pi.single_eq_same]
          have hI0 : (⟨I.1 - 0, fun j hj => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le (I.1 j) ((0 : Fin (L + 1) →₀ ℕ) j)).trans (I.2 j hj)⟩ :
              Index) = I := Subtype.ext (tsub_zero I.1)
          exact congrArg (algebraMap ℂ R z * ·)
            (congrArg (fun K : Index => ((b K : pieces _).1 : R)) hI0)
        · intro J _ hJne
          have hJ0 : (⟨J.1, fun j hj => (Finset.mem_Iic.mp J.2 j).trans (I.2 j hj)⟩ : Index) ≠
              zeroIndex := by
            intro heq
            apply hJne
            apply Subtype.ext
            exact congrArg (Subtype.val : Index → _) heq
          simp only [Submodule.coe_subtype, u, Pi.single_eq_of_ne hJ0, ZeroMemClass.coe_zero,
            zero_mul, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_attach _ ⟨0, h0mem⟩)).elim
      · have hn' : v ≠ (0 : ℤ) + n := by omega
        rw [DirectSum.of_eq_of_ne (0 + n) v _ hn', DirectSum.of_eq_of_ne n v _ (Ne.symm hn)]
        have hz0 : (((0 : family v) I : pieces _).1 : R) = 0 := rfl
        rw [hz0, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro f g v I
    rw [hcoeff₀, hcoeff₀, hcoeff₀, cast_eq, cast_eq, cast_eq]
    have h1 : signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity (f + g) v I =
        signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity f v I +
          signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity g v I :=
      hadd f g v I
    dsimp only [d, ε] at h1
    rw [h1, map_add]
  · intro v I
    rw [hcoeff₀, cast_eq]
    have h1 : signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity 0 v I = 0 :=
      hzero v I
    dsimp only [d, ε] at h1
    rw [h1, map_zero]
  · intro z f v I
    rw [hcoeff₀, hcoeff₀, cast_eq, cast_eq]
    have h1 : signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity (sc₀ z * f) v I =
        z • signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity f v I :=
      hsmul z f v I
    dsimp only [d, ε] at h1
    rw [h1, map_smul, smul_eq_mul]

/-- On any signed series ring over a `ℤ`-graded commutative `k`-algebra, every central scalar
from `k` lies in the degree-zero homogeneous subgroup. -/
theorem signedSeries_scalar_mem_zero
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (pieces : ℤ → Submodule k R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (D₀ : type_of% (HodgeAtoms.signedSeriesRingData (𝕜 := k) (R := R) pieces d ε hEven hParity))
    (hD : D₀ = HodgeAtoms.signedSeriesRingData (𝕜 := k) (R := R) pieces d ε hEven hParity)
    (z : k) :
    D₀.2.1.1 (algebraMap k R z) ∈ D₀.2.2 0 := by
  subst hD
  let completion := gradedCompletionIdentification_coefficientRing
    (𝕜 := k) (R := R) pieces d ε hEven hParity
  have hmem : algebraMap k R z ∈ pieces 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (pieces 0) z (SetLike.one_mem_graded (A := pieces))
  have hof := completion.choose_spec.2.1.choose_spec.1 0 ⟨algebraMap k R z, hmem⟩
  refine ⟨Pi.single ⟨0, by intro j _; simp⟩ ⟨algebraMap k R z, by simpa using hmem⟩, ?_⟩
  exact hof.symm

/-- On the bulk series ring, every central complex scalar lies in the degree-zero homogeneous
subgroup. -/
theorem bulkSeries_scalar_mem_zero
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (z : ℂ) :
    (bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1
      (algebraMap ℂ (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) z) ∈
    (bulkSeriesRing Y A hA L φ deg hφ hunit).2.2 0 := by
  let N := TopologicalSpace.dim Y.over.left
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let d : Fin (L + 1) → ℤ := fun j => 2 - (deg j : ℤ)
  let ε : Fin (L + 1) → ZMod 2 := fun j => (deg j : ZMod 2)
  let pieces : ℤ → Submodule ℂ R := fun v =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over N) v).comap R.val.toLinearMap
  have h : ∃ _ : GradedAlgebra pieces, (∀ v : ℤ, Odd v → pieces v = ⊥) ∧
      (∀ j, (d j : ZMod 2) = ε j) := by
    obtain ⟨grading, hEven, hParity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  let : GradedAlgebra pieces := h.choose
  have hD : bulkSeriesRing Y A hA L φ deg hφ hunit =
      HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε
        h.choose_spec.1 h.choose_spec.2 := rfl
  revert hD
  generalize bulkSeriesRing Y A hA L φ deg hφ hunit = D₀
  intro hD
  exact signedSeries_scalar_mem_zero (R := R) pieces d ε h.choose_spec.1 h.choose_spec.2 D₀ hD z

/-- On the bulk series ring, the degree-parity graded sign endomorphism fixes central complex
scalars. -/
theorem bulkSeries_twist_scalar
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i : Fin (L + 1)) (z : ℂ) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let S := (bulkSeriesRing Y A hA L φ deg hφ hunit).1
    let scalar : ℂ →+* S := (bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1.comp
      (algebraMap ℂ (novikovRing ℂ Y.over N A hA))
    let twist : Fin (L + 1) → S →+ S := fun j => by
      dsimp only [S, bulkSeriesRing, signedSeriesRingData]
      refine @gradedSign ℤ _ ?_ ?_ (fun w' => Odd (deg j) ∧ Odd w') _
    twist i (scalar z) = scalar z := by
  intro N S scalar twist
  have hmem := bulkSeries_scalar_mem_zero Y A hA L φ deg hφ hunit z
  dsimp only [scalar]
  rw [RingHom.comp_apply]
  dsimp only [N, twist, S, bulkSeriesRing, signedSeriesRingData, id_eq] at hmem ⊢
  obtain ⟨u, hu⟩ := hmem
  refine Eq.trans (congrArg _ hu.symm) (Eq.trans ?_ hu)
  exact gradedSign_of_zero (fun w' => Odd (deg i) ∧ Odd w') (fun h0 => Int.not_odd_zero h0.2) u

/-- On constant coefficient vectors, the big quantum product equals the triple sum of central
scalar multiples of the three-point bulk correlator series. -/
theorem quantumProduct_constants_sum
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (x y : Fin (L + 1) → ℂ) (l : Fin (L + 1)) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom := inferInstance
    let S := (bulkSeriesRing Y A hA L φ deg hφ hunit).1
    let scalar : ℂ →+* S := (bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1.comp
      (algebraMap ℂ (novikovRing ℂ Y.over N A hA))
    let product := (quantumProduct Y A hA L φ deg hφ hunit).1
    let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit
    let bases := quantumPoincareBasis Y φ
    let P : Fin (L + 1) → Fin (L + 1) → ℂ := fun k l => bases.1.repr (bases.2.1 k) l
    product (fun t => scalar (x t)) (fun t => scalar (y t)) l =
      ∑ a, ∑ b, ∑ k, scalar (x a * y b * P k l) * c a b k := by
  intro N S scalar product c bases P
  let twist : Fin (L + 1) → S →+ S := fun i => by
    dsimp only [S, bulkSeriesRing, signedSeriesRingData]
    refine @gradedSign ℤ _ ?_ ?_ (fun w' => Odd (deg i) ∧ Odd w') _
  have hprod : product (fun t => scalar (x t)) (fun t => scalar (y t)) l =
      ∑ a, ∑ b, (scalar (x a) * twist a (scalar (y b))) * (∑ k, c a b k * scalar (P k l)) := rfl
  rw [hprod]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [bulkSeries_twist_scalar Y A hA L φ deg hφ hunit a (y b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomm : c a b k * scalar (P k l) = scalar (P k l) * c a b k :=
    ((bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.2
      (algebraMap ℂ (novikovRing ℂ Y.over N A hA) (P k l)) (c a b k)).symm
  rw [hcomm, ← mul_assoc, ← map_mul scalar, ← map_mul scalar]

/-- Numerical bulk series coefficient extraction is additive, kills zero, and pulls out left
multiplication by central complex scalars. -/
theorem numericalBulkSeriesCoefficient_linear
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    (∀ (f g : (bulkSeriesRing Y A hA L φ deg hφ hunit).1) (w : ℤ)
        (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit (f + g) w K curve =
        numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit f w K curve +
          numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit g w K curve) ∧
    (∀ (w : ℤ) (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit 0 w K curve = 0) ∧
    (∀ (z : ℂ) (f : (bulkSeriesRing Y A hA L φ deg hφ hunit).1) (w : ℤ)
        (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
          (((bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1.comp
            (algebraMap ℂ (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA))) z * f)
          w K curve =
        z * numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit f w K curve) := by
  let N := TopologicalSpace.dim Y.over.left
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let d : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  let pieces : ℤ → Submodule ℂ R := fun v =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over N) v).comap R.val.toLinearMap
  have h : ∃ _ : GradedAlgebra pieces, (∀ v : ℤ, Odd v → pieces v = ⊥) ∧
      (∀ i, (d i : ZMod 2) = ε i) := by
    obtain ⟨grading, hEven, hParity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  let : GradedAlgebra pieces := h.choose
  have hD : bulkSeriesRing Y A hA L φ deg hφ hunit =
      HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε
        h.choose_spec.1 h.choose_spec.2 := rfl
  obtain ⟨hcar, hcast_coeff⟩ := bulkSeries_coefficient_cast Y A hA L φ deg hφ hunit h
  let ev : R →ₗ[ℂ] ℂ :=
    { toFun := fun r => (R.val r).coeff curve
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  revert hcar hcast_coeff
  generalize numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit = coeff₀
  revert coeff₀ hD
  generalize bulkSeriesRing Y A hA L φ deg hφ hunit = D₀
  intro hD coeff₀ hcar hc
  exact signedSeriesCoefficient_linear (R := R) L deg pieces h.choose_spec.1 h.choose_spec.2
    D₀ hD hcar ev (fun f v I => coeff₀ f v I curve) (fun f v I => hc f v I curve)

/-- On constant coefficient vectors, the big quantum product expands in the three-point series
and the left-dual coordinates, and both coefficient extraction and linear substitution respect
this expansion. -/
@[blueprint "quantum_product_constants_expansion"]
theorem quantumProduct_constants_expansion
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom := inferInstance
    let S := (bulkSeriesRing Y A hA L φ deg hφ hunit).1
    let scalar : ℂ →+* S := (bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1.comp
      (algebraMap ℂ (novikovRing ℂ Y.over N A hA))
    let product := (quantumProduct Y A hA L φ deg hφ hunit).1
    let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit
    let bases := quantumPoincareBasis Y φ
    let P : Fin (L + 1) → Fin (L + 1) → ℂ := fun k l => bases.1.repr (bases.2.1 k) l
    let coeff := numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
    let substCoeff := signedBulkLinearSubstitutionCoefficient Y A hA L φ deg hφ hunit
    ∀ (x y : Fin (L + 1) → ℂ) (l : Fin (L + 1)) (w : ℤ)
      (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
      (curve : effectiveNumericalCurveClasses Y.over.hom),
      coeff (product (fun t => scalar (x t)) (fun t => scalar (y t)) l) w K curve =
        ∑ a, ∑ b, ∑ k, x a * y b * P k l * coeff (c a b k) w K curve ∧
      ∀ M : Fin (L + 1) → Fin (L + 1) → ℂ,
        substCoeff M (product (fun t => scalar (x t)) (fun t => scalar (y t)) l) w K curve =
          ∑ a, ∑ b, ∑ k, x a * y b * P k l * substCoeff M (c a b k) w K curve := by
  intro N S scalar product c bases P coeff substCoeff x y l w K curve
  obtain ⟨hadd, hzero, hsmul⟩ :=
    numericalBulkSeriesCoefficient_linear Y A hA L φ deg hφ hunit curve
  have hsum : ∀ (s : Finset (Fin (L + 1))) (f : Fin (L + 1) → S) (w' : ℤ)
      (K' : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      coeff (∑ i ∈ s, f i) w' K' curve = ∑ i ∈ s, coeff (f i) w' K' curve := by
    intro s f w' K'
    dsimp only [coeff]
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, hzero]
    | cons a s ha ih => rw [Finset.sum_cons, hadd, ih, Finset.sum_cons]
  have hcoeff_main : ∀ (w' : ℤ)
      (K' : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      coeff (product (fun t => scalar (x t)) (fun t => scalar (y t)) l) w' K' curve =
        ∑ a, ∑ b, ∑ k, x a * y b * P k l * coeff (c a b k) w' K' curve := by
    intro w' K'
    rw [quantumProduct_constants_sum Y A hA L φ deg hφ hunit x y l]
    simp_rw [hsum]
    dsimp only [coeff, scalar, N]
    simp_rw [hsmul]
    rfl
  refine ⟨hcoeff_main w K, fun M => ?_⟩
  have hflat := signedBulkLinearSubstitutionCoefficient_of_coeff_sum Y A hA L φ deg hφ hunit
    (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1) × Fin (L + 1)))
    (fun q => x q.1 * y q.2.1 * P q.2.2 l)
    (product (fun t => scalar (x t)) (fun t => scalar (y t)) l)
    (fun q => c q.1 q.2.1 q.2.2) curve
    (fun v I => (hcoeff_main v I).trans (by simp only [Fintype.sum_prod_type] <;> rfl)) M w K
  simp only [Fintype.sum_prod_type] at hflat
  exact hflat

end HodgeAtoms

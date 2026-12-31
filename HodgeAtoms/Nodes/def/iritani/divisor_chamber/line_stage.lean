module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.action
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.lambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_chern
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.line_exponent
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_series.api
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
/-- A stabilized Laurent coordinate description of the input passes through
the QRR stage action by multiplication by the mapped exponential. -/
theorem qrrStageOperator_stable_laurent {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H) (hw : ∀ α, weight α ≠ 0)
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [IsScalarTower ℚ ℂ R]
    (i : R →ₐ[ℂ] H[T;T⁻¹]) (P : PowerSeries R) (hP : PowerSeries.constantCoeff P = 0)
    (hc : ∀ e, i (PowerSeries.coeff e P) =
      ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e+1),
        qrrCoefficient (weight α) e lm.2 •
          (LaurentPolynomial.C (ch α lm.1) * LaurentPolynomial.T ((lm.2 : ℤ) - 1)))
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (d : Γ) (even : {u // Even (w u)} →₀ ℕ) (odd : Finset ({u // Odd (w u)}))
    (x : ∀ n, LoopStage ω w pos H n) (f : LaurentSeries H[T;T⁻¹]) (o : ℤ)
    (hf0 : ∀ k < o, f.coeff k = 0)
    (hrep : ∀ (k : ℕ) (q : ℤ) (j : I), ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n (q+1) j (x n) →
      (polyBasis Γ w).repr v ((k,d),(even,odd)) = φ.repr ((f.coeff (k+o)).coeff q) j)
    (L : ℕ) (p : ℤ) (b : I) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n (p+1) b
        (qrrStageOperator ω w pos H weight ch hw n (x n)) →
      (polyBasis Γ w).repr v ((L,d),(even,odd)) =
        φ.repr (((HahnSeries.ofPowerSeries ℤ H[T;T⁻¹] (PowerSeries.map i.toRingHom
          (PowerSeries.subst P (PowerSeries.exp R))) * f).coeff ((L : ℤ) + o)).coeff p) b := by
  obtain ⟨Nlam, hNlam⟩ := exists_stageLambda_coordinates w ω pos
    hω hω0 d even odd L
  choose Nrep hNrep using hrep
  let Nfin : ℕ :=
    (Finset.range (L + 1)).sup fun k =>
      (Finset.Icc (p - (L : ℤ)) (p + (L : ℤ))).sup fun q =>
        Finset.univ.sup fun idx : I => Nrep k q idx
  refine ⟨max (max L Nlam) Nfin, fun n hn v hv => ?_⟩
  have hLn : L ≤ n := le_trans (le_trans (le_max_left L Nlam) (le_max_left _ Nfin)) hn
  have hNlam_le : Nlam ≤ n := le_trans (le_trans (le_max_right L Nlam) (le_max_left _ Nfin)) hn
  have hNfin_le : Nfin ≤ n := le_trans (le_max_right (max L Nlam) Nfin) hn
  obtain ⟨A, hA_mk, hA_lam⟩ := hNlam n hNlam_le
  have hy : ∀ k ≤ L, ∀ q : ℤ, p - (L : ℤ) ≤ q → q ≤ p + (L : ℤ) → ∀ idx : I,
      A k (loopCoord ω w pos φ n (q + 1) idx (x n)) =
        φ.repr ((f.coeff ((k : ℤ) + o)).coeff q) idx := by
    intro k hk q hlo hhi idx
    have hNkq : Nrep k q idx ≤ n := by
      refine le_trans ?_ hNfin_le
      refine le_trans ?_ (Finset.le_sup
        (f := fun k => (Finset.Icc (p - (L : ℤ)) (p + (L : ℤ))).sup fun q =>
          Finset.univ.sup fun idx : I => Nrep k q idx)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      refine le_trans ?_ (Finset.le_sup
        (f := fun q => Finset.univ.sup fun idx : I => Nrep k q idx)
        (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
      exact Finset.le_sup (f := fun idx : I => Nrep k q idx) (Finset.mem_univ idx)
    obtain ⟨w, hw_eq⟩ := Ideal.Quotient.mk_surjective
      (loopCoord ω w pos φ n (q + 1) idx (x n))
    rw [← hw_eq, hA_mk k hk w, hNrep k q idx n hNkq w hw_eq]
  rw [← hA_mk L le_rfl v,hv]
  exact qrrStageOperator_laurent ω w pos φ weight ch hw i P hP hc n L hLn p b A hA_lam
    (x n) f o hf0 hy

/-- Rescaling the expansion variable and shifting the Laurent origin
transport the stabilized stage action to scalar Del multiplication. -/
theorem qrrStageOperator_rescaled {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H) (hw : ∀ α, weight α ≠ 0)
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [IsScalarTower ℚ ℂ R]
    (i : LaurentPolynomial R →ₐ[ℂ] LaurentPolynomial H)
    (a : ℤ) (ha : a ≠ 0) (E : LaurentPolynomial R)
    (hc : ∀ k, i (PowerSeries.coeff k (PowerSeries.rescale (a : LaurentPolynomial R)
        (scalarDelExponent E))) =
      ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k+1),
        qrrCoefficient (weight α) k lm.2 •
          (LaurentPolynomial.C (ch α lm.1) * LaurentPolynomial.T ((lm.2 : ℤ) - 1)))
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (d : Γ) (even : {u // Even (w u)} →₀ ℕ) (odd : Finset ({u // Odd (w u)}))
    (x y : ∀ n, LoopStage ω w pos H n)
    (ht : ∀ n, y n = qrrStageOperator ω w pos H weight ch hw n (x n))
    (g : LaurentSeries H[T;T⁻¹]) (o t : ℤ) (hf : ∀ k < o, g.coeff k = 0)
    (hrep : ∀ (k : ℕ) (q : ℤ) (j : I), ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n q j (x n) →
      (polyBasis Γ w).repr v ((k,d),(even,odd)) = (a : ℂ) ^ ((k : ℤ) - t) *
        φ.repr ((g.coeff (k+o)).coeff (q-1)) j)
    (L : ℕ) (K : ℤ) (b : I) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n K b (y n) →
      (polyBasis Γ w).repr v ((L,d),(even,odd)) = (a : ℂ) ^ ((L : ℤ) - t) *
        φ.repr ((((scalarDelSeries E).map i.toRingHom * g).coeff ((L : ℤ) + o)).coeff (K-1)) b := by
  let Q := PowerSeries.rescale (a : LaurentPolynomial R) (scalarDelExponent E)
  have hQ : PowerSeries.constantCoeff Q = 0 := by
    unfold Q
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,
      scalarDelExponent_coeff,ite_eq_left rfl,mul_zero]
  have ho (j : ℕ) : (j : ℤ) + o - (o + t) = j - t := by omega
  obtain ⟨f,hf1,hf2⟩ := qrrLineRescale_mul i.toRingHom a ha E g (o + t)
  have hf0 (k : ℤ) (hk : k < o) : f.coeff k = 0 := by
    rw [hf1,hf k hk,smul_zero]
  let p := K-1
  have hin : ∀ (k : ℕ) (q : ℤ) (j : I), ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n (q+1) j (x n) →
      (polyBasis Γ w).repr v ((k,d),(even,odd)) = φ.repr ((f.coeff (k+o)).coeff q) j := by
    intro k q j
    obtain ⟨N,hN⟩ := hrep k (q+1) j
    refine ⟨N,fun n hn v hv => ?_⟩
    rw [hN n hn v hv,add_sub_cancel_right,hf1,ho,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
  obtain ⟨N,hN⟩ := qrrStageOperator_stable_laurent ω w pos φ
    weight ch hw i Q hQ hc hω hω0 d even odd x f o hf0 hin L p b
  refine ⟨N,fun n hn v hv => ?_⟩
  rw [ht n,← show p+1 = K by unfold p; omega] at hv
  have hact := hN n hn v hv
  rw [hf2,ho,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,map_smul,
    Finsupp.smul_apply,smul_eq_mul] at hact
  exact hact

variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- Under the inclusion of central coefficients, the signed Del exponent
is the positive QRR exponent for the singleton weight family. -/
theorem qrrLineStage_exponent
    (a : ℤ) (ha : a = -1 ∨ a = 1)
    (line : InvertibleSheaf Y.scheme)
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (hV : ∀ i, Nonempty ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line).obj))
    (E : Subalgebra.center ℂ HC)
    (heuler : gradedBundleEquivariantEulerClass Y {a} V =
      (a : LaurentPolynomial HC) * LaurentPolynomial.T 1 - LaurentPolynomial.C E.val)
    :
    let R := ↥(Subalgebra.center ℂ HC)
    letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
    let inc := AddMonoidAlgebra.mapRingHom ℤ (Subalgebra.center ℂ HC).val.toRingHom
    let Q := PowerSeries.rescale (a : LaurentPolynomial R) (scalarDelExponent (LaurentPolynomial.C E))
    ∀ k, inc (PowerSeries.coeff k Q) =
      ∑ α : ({a} : Finset ℤ), ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k+1),
        qrrCoefficient (α : ℤ) k lm.2 • (LaurentPolynomial.C (weightChernCharacter Y V α lm.1) *
          LaurentPolynomial.T ((lm.2 : ℤ) - 1)) := by
  intro R inc Q
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have : IsScalarTower ℚ ℂ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let iR : LaurentPolynomial R →ₐ[ℂ] LaurentPolynomial HC :=
    { inc with
      commutes' := by
        intro c
        rw [LaurentPolynomial.algebraMap_apply,LaurentPolynomial.algebraMap_apply]
        exact LaurentPolynomial.mapRingHom_C _ _ }
  let e := LaurentPolynomial.C E
  have hc : ∀ k, iR (PowerSeries.coeff k Q) =
      ∑ α : ({a} : Finset ℤ), ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k+1),
        qrrCoefficient (α : ℤ) k lm.2 • (LaurentPolynomial.C (weightChernCharacter Y V α lm.1) *
          LaurentPolynomial.T ((lm.2 : ℤ) - 1)) := by
    intro k
    let i : ({a} : Finset ℤ) := ⟨a,Finset.mem_singleton_self a⟩
    have huniv : (Finset.univ : Finset (↥({a} : Finset ℤ))) = {i} := by
      ext x
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp x.2)
    have hq := qrrLineExponent_coeff a ha e k
    rw [map_intCast] at hq
    rw [huniv,Finset.sum_singleton,hq,map_sum]
    apply Finset.sum_congr rfl
    intro lm _
    have hC : iR e = LaurentPolynomial.C E.val := LaurentPolynomial.mapRingHom_C _ _
    have hT (z : ℤ) : iR (LaurentPolynomial.T z) = LaurentPolynomial.T z :=
      LaurentPolynomial.mapRingHom_T _ _
    rw [weightChernCharacter_def,qrrLineCh_of_euler Y a line V hV E heuler,
      ← qrrCoefficient_eq_rat,map_mul,map_mul,map_pow,map_neg,hC,hT,
      IsScalarTower.algebraMap_apply ℚ ℂ (LaurentPolynomial R),AlgHom.commutes,
      map_div₀,map_natCast,div_eq_mul_inv,map_mul,Algebra.smul_def,Algebra.smul_def,
      map_mul,map_pow,map_neg]
    simp only [LaurentPolynomial.algebraMap_apply,mul_assoc]
    rfl
  exact hc

/-- On one finite bulk monomial, the positive QRR stage operator acts by
the signed single-line scalar series on stabilized Laurent coordinates. -/
theorem lineQrrStage_scalarDel
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (a : ℤ) (ha : a = -1 ∨ a = 1) (ha0 : 0 ∉ ({a} : Finset ℤ))
    (line : InvertibleSheaf Y.scheme)
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (hV : ∀ i, Nonempty ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line).obj))
    (E : Subalgebra.center ℂ HC)
    (heuler : gradedBundleEquivariantEulerClass Y {a} V =
      (a : LaurentPolynomial HC) * LaurentPolynomial.T 1 - LaurentPolynomial.C E.val)
    {r : ℕ} [NeZero r]
    (φ : Module.Basis (Fin r) ℂ HC) (degree : Fin r → ℕ)
    (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (unitIndex : Fin r) (hunit : degree unitIndex = 0)
    (hone : φ unitIndex = (1 : HC))
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    (U : Finset (Fin r ×ₗ (ℕ ×ₗ ℤ)))
    (u : (qrrAdmissibleCompletion Y 𝒜 h𝒜 (bulkPos (U := U)) bulkPos_strictMono
      (bulkWeightOfFinset degree U)).admissibleInputs) :
    let hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree i) :=
      fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)
    let D := effectiveNumericalCurveClasses Y.over.hom
    let B := Fin r ×ₗ (ℕ ×ₗ ℤ)
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let w := bulkWeightOfFinset degree U
    let pos := bulkPos (U := U)
    let ord := qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono w ∅ (Finset.notMem_empty 0)
      (fun α => False.elim (Finset.notMem_empty α.1 α.2))
    let P := ord.jFunction φ degree hφ u
    let emb := Function.Embedding.subtype (· ∈ U)
    let rd := bundleFirstChernDegree Y (V ⟨a, Finset.mem_singleton_self a⟩)
    let off (d : D) (m : B →₀ ℕ) :=
      rd d - m.sum (fun b k => (k : ℤ) * bulkLam b)
    let R := ↥(Subalgebra.center ℂ HC)
    letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
    let inc := AddMonoidAlgebra.mapRingHom ℤ (Subalgebra.center ℂ HC).val.toRingHom
    let Δ := (scalarDelSeries (LaurentPolynomial.C E)).map inc
    let tw := qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono w {a} ha0 V
    let T := tw.operator P
    ∀ (g : D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial HC)) (d : D) (m : ↥U →₀ ℕ)
      (even : {u // Even (w u)} →₀ ℕ) (odd : Finset {u // Odd (w u)}),
        (∀ u h, even ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ odd then 1 else 0) →
        (∀ j, j < off d (m.embDomain emb) → (g d m).coeff j = 0) →
        (∀ (L : ℕ) (k : ℤ) (b : Fin r),
        ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D w,
          Ideal.Quotient.mk (filtration ω w pos n) f =
            loopCoord ω w pos φ n k b (P.1 n) →
          (polyBasis D w).repr f ((L,d),(even,odd)) =
            (a : ℂ) ^ ((L : ℤ) - m.sum (fun u c => (c : ℤ) * bulkLam u.1)) *
              φ.repr (((g d m).coeff (L + off d (m.embDomain emb))).coeff (k-1)) b) →
        ∀ (L : ℕ) (k : ℤ) (b : Fin r),
        ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D w,
          Ideal.Quotient.mk (filtration ω w pos n) f =
            loopCoord ω w pos φ n k b (T.1 n) →
          (polyBasis D w).repr f ((L,d),(even,odd)) =
            (a : ℂ) ^ ((L : ℤ) - m.sum (fun u c => (c : ℤ) * bulkLam u.1)) *
              φ.repr (((Δ * g d m).coeff (L + off d (m.embDomain emb))).coeff (k-1)) b := by
  intro hφ D B ω w pos ord P emb rd off R inc Δ tw T g d m even odd _ _ hf hrep L K b
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have : IsScalarTower ℚ ℂ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let iR : LaurentPolynomial R →ₐ[ℂ] LaurentPolynomial HC :=
    { inc with
      commutes' := by
        intro c
        rw [LaurentPolynomial.algebraMap_apply,LaurentPolynomial.algebraMap_apply]
        exact LaurentPolynomial.mapRingHom_C _ _ }
  have hw : ∀ α : ({a} : Finset ℤ), (α : ℤ) ≠ 0 := fun α hα => ha0 (hα ▸ α.2)
  have hc := qrrLineStage_exponent Y a ha line V hV E heuler
  have hω0 : ∀ d₁ : D, 0 ≤ ω d₁ := by
    intro d₁
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      exact le_of_eq (map_zero ω).symm
    · exact le_of_lt (positiveEnergyOnEffectiveNumericalClasses Y 𝒜
        (smoothProjectiveComplexVariety_isGrothendieckProjective Y) h𝒜 d₁ hd₁)
  have ht (n : ℕ) : T.1 n = qrrStageOperator ω w pos (CohomologyRing Y)
      (fun α : ({a} : Finset ℤ) => (α : ℤ)) (weightChernCharacter Y V) hw n (P.1 n) := by
    unfold T tw
    rw [qrrNormalizedTwist_operator,qrrOperator_apply_val]
  exact qrrStageOperator_rescaled ω w pos φ
    (fun α : ({a} : Finset ℤ) => (α : ℤ)) (weightChernCharacter Y V) hw
    iR a (by omega) (LaurentPolynomial.C E) hc (fun d₁ d₂ => map_add ω d₁ d₂) hω0
    d even odd P.1 T.1 ht (g d m) (off d (m.embDomain emb))
    (m.sum (fun u c => (c : ℤ) * bulkLam u.1)) hf hrep L K b
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.change.«bf02a1598ebfa9f7b92ec05b».shift_module_action
public import TauCeti.LinearAlgebra.TensorProduct.Basis

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
     ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "F[" X ", " I "]" => ComplexPoint (masterEquivariantTarget X I).over
local notation "D[" X ", " I "]" =>
  effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap
local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)

/-- The forward map `Polynomial (Polynomial ℂ) ≃ₐ[ℂ] MvPolynomial Bool ℂ` used to present
two-parameter power series as polynomials in one variable with polynomial coefficients. -/
private def mvBoolTo : Polynomial (Polynomial ℂ) →ₐ[ℂ] MvPolynomial Bool ℂ :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X true)) (MvPolynomial.X false)
    (fun _ => Commute.all _ _)

/-- The inverse map `MvPolynomial Bool ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ)`,
sending the equivariant parameter `true` to the constant polynomial `λ`. -/
private def mvBoolInv : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval
    (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)

private theorem mvBoolTo_C (q : Polynomial ℂ) :
    mvBoolTo (Polynomial.C q) = Polynomial.aeval (MvPolynomial.X true) q := by
  unfold mvBoolTo
  rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
  rfl

private theorem mvBoolTo_X : mvBoolTo Polynomial.X = MvPolynomial.X false := by
  unfold mvBoolTo
  rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

private theorem mvBoolInv_X (b : Bool) :
    mvBoolInv (MvPolynomial.X b) = if b then Polynomial.C Polynomial.X else Polynomial.X := by
  unfold mvBoolInv
  rw [MvPolynomial.aeval_X]

private theorem mvBoolTo_comp_mvBoolInv :
    mvBoolTo.comp mvBoolInv = AlgHom.id ℂ (MvPolynomial Bool ℂ) := by
  apply MvPolynomial.algHom_ext
  intro b
  cases b <;>
    simp [mvBoolInv_X, mvBoolTo_C, mvBoolTo_X, Polynomial.aeval_X]

private theorem mvBoolInv_comp_mvBoolTo :
    mvBoolInv.comp mvBoolTo = AlgHom.id ℂ (Polynomial (Polynomial ℂ)) := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    show mvBoolInv (mvBoolTo (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
    simp [mvBoolTo_C, Polynomial.aeval_X, mvBoolInv_X]
  · show mvBoolInv (mvBoolTo Polynomial.X) = Polynomial.X
    simp [mvBoolTo_X, mvBoolInv_X]

/-- Polynomials in one variable over `Polynomial ℂ` are the same as the two-variable
polynomial ring `MvPolynomial Bool ℂ` (the variable is `z`, the coefficient ring parameter `λ`). -/
private def mvPolynomialBoolEquiv : Polynomial (Polynomial ℂ) ≃ₐ[ℂ] MvPolynomial Bool ℂ :=
  AlgEquiv.ofAlgHom mvBoolTo mvBoolInv mvBoolTo_comp_mvBoolInv mvBoolInv_comp_mvBoolTo

private theorem mvPolynomialBoolEquiv_apply (p : Polynomial (Polynomial ℂ)) :
    mvPolynomialBoolEquiv p = mvBoolTo p :=
  rfl

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The Borel equivariant cohomology ring, viewed as a `Polynomial ℂ`-module over the
equivariant parameter. -/
local instance : Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ) :=
  Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom

/-- The equivariant parameter `λ` maps to the constant polynomial `λ` in Borel cohomology;
the map on polynomials `λ` is the polynomial with that class as coefficients. -/
private theorem algebraMap_aeval_true :
    ∀ q : Polynomial ℂ,
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (Polynomial.aeval (MvPolynomial.X true) q) =
        Polynomial.C (Polynomial.aeval (borelLambda Y ℂ) q) := by
  intro q
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n a =>
    have hR : Polynomial.aeval (borelLambda Y ℂ) (Polynomial.monomial n a)
        = algebraMap ℂ (BorelCohomologyRing Y ℂ) a * borelLambda Y ℂ ^ n := by
      rw [Polynomial.aeval_monomial]
    have hparam : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) :=
      borelLoopParamCenterHom_X_true Y _
    rw [hR, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
      borelLoopAlgebra_algebraMap_C Y a, hparam,
      ← map_pow, ← map_mul]

/-- The coefficient of `z^k` in `s • (C h)` is the action of the `k`-th coefficient of the
two-variable presentation of `s`: the basis-expansion compatibility used for injectivity. -/
private theorem mvBoolTo_smul_C_coeff (h : BorelCohomologyRing Y ℂ) (k : ℕ) :
    ∀ g : Polynomial (Polynomial ℂ),
      (mvBoolTo g • Polynomial.C h).coeff k = (g.coeff k) • h := by
  intro g
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    have hsmul : ∀ (a : Polynomial ℂ) (h : BorelCohomologyRing Y ℂ),
        a • h = Polynomial.aeval (borelLambda Y ℂ) a * h := fun _ _ => rfl
    have hRhs : (Polynomial.C a * Polynomial.X ^ n).coeff k = if k = n then a else 0 :=
      Polynomial.coeff_C_mul_X_pow a n k
    rw [← Polynomial.C_mul_X_pow_eq_monomial, hRhs, map_mul, map_pow, mvBoolTo_C,
      mvBoolTo_X, Algebra.smul_def, map_mul, map_pow, algebraMap_aeval_true Y a,
      borelLoopAlgebra_algebraMap_X_false Y,
      mul_assoc, ((Polynomial.commute_X (Polynomial.C h)).pow_left n).eq, ← mul_assoc,
      ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkne
    · exact (hsmul a h).symm
    · exact (zero_smul _ _).symm

/-- The coefficient of `z^k` in `s • C h` is the `k`-th coefficient of `s` (in the two-variable
presentation) acting on `h`. -/
private theorem mvPolynomialBoolEquiv_smul_C_coeff (s : MvPolynomial Bool ℂ)
    (h : BorelCohomologyRing Y ℂ) (k : ℕ) :
    (s • Polynomial.C h).coeff k = ((mvPolynomialBoolEquiv.symm s).coeff k) • h := by
  have key := mvBoolTo_smul_C_coeff Y h k (mvPolynomialBoolEquiv.symm s)
  rw [← mvPolynomialBoolEquiv_apply] at key
  rw [AlgEquiv.apply_symm_apply] at key
  exact key

variable {L : ℕ}

/-- The map `f ↦ ∑ i, f i • C (φ i)` from two-variable polynomial coefficient lists to the
Borel loop polynomial ring, for a homogeneous `(Polynomial ℂ)`-basis `φ` of Borel cohomology. -/
def ELinOf (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) (BorelCohomologyRing Y ℂ)) :
    (Fin (L + 1) → MvPolynomial Bool ℂ) →ₗ[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Y ℂ where
  toFun f := ∑ i, f i • Polynomial.C (φ i)
  map_add' f₁ f₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    show ∑ i, (c • f) i • Polynomial.C (φ i) = c • ∑ i, f i • Polynomial.C (φ i)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply]
    show (c • f i) • Polynomial.C (φ i) = c • f i • Polynomial.C (φ i)
    rw [show (c • f i : MvPolynomial Bool ℂ) = c * f i from rfl,
      Algebra.smul_def (c * f i) (Polynomial.C (φ i)), map_mul, mul_assoc,
      ← Algebra.smul_def, ← Algebra.smul_def]

/-- On a single coordinate vector, `ELinOf` returns the corresponding constant polynomial
in the basis element. -/
theorem ELinOf_single (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
    (BorelCohomologyRing Y ℂ)) (i : Fin (L + 1)) :
    ELinOf Y φ ((Pi.single i (1 : MvPolynomial Bool ℂ) : Fin (L + 1) → MvPolynomial Bool ℂ)) =
      Polynomial.C (φ i) := by
  change (∑ k, ((Pi.single i (1 : MvPolynomial Bool ℂ) : Fin (L + 1) → MvPolynomial Bool ℂ)) k •
      Polynomial.C (φ k)) = Polynomial.C (φ i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro hi
    simp at hi

/-- The `k`-th `z`-coefficient of `ELinOf φ f` in terms of the two-variable presentation of
each coefficient. -/
private theorem ELinOf_apply_coeff (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
    (BorelCohomologyRing Y ℂ)) (f : Fin (L + 1) → MvPolynomial Bool ℂ) (k : ℕ) :
    ((ELinOf Y φ) f).coeff k = ∑ i, ((mvPolynomialBoolEquiv.symm (f i)).coeff k) • φ i := by
  show (∑ i, f i • Polynomial.C (φ i)).coeff k = _
  have e : (∑ i, f i • Polynomial.C (φ i)).coeff k
      = (Polynomial.lcoeff (BorelCohomologyRing Y ℂ) k) (∑ i, f i • Polynomial.C (φ i)) :=
    (Polynomial.lcoeff_apply _ _).symm
  rw [e, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.lcoeff_apply]
  exact mvPolynomialBoolEquiv_smul_C_coeff Y (f j) (φ j) k

theorem ELinOf_injective (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
    (BorelCohomologyRing Y ℂ)) :
    Function.Injective (ELinOf Y φ) := by
  intro f₁ f₂ h
  have hzero : ∀ z : Fin (L + 1) → MvPolynomial Bool ℂ,
      ELinOf Y φ z = 0 → ∀ i, z i = 0 := by
    intro z hz i
    have hcoeffs : ∀ k, (mvPolynomialBoolEquiv.symm (z i)).coeff k = 0 := by
      intro k
      have h1 : ((ELinOf Y φ) z).coeff k = 0 := by
        rw [hz]
        exact Polynomial.coeff_zero (R := BorelCohomologyRing Y ℂ) k
      rw [ELinOf_apply_coeff Y φ z k] at h1
      exact Fintype.linearIndependent_iff.mp φ.linearIndependent
        (fun j => (mvPolynomialBoolEquiv.symm (z j)).coeff k) h1 i
    have hz0 : mvPolynomialBoolEquiv.symm (z i) = 0 :=
      Polynomial.ext fun n => by rw [hcoeffs n]; simp
    have h0 := congrArg mvPolynomialBoolEquiv hz0
    rw [AlgEquiv.apply_symm_apply, map_zero] at h0
    exact h0
  have hsub : ELinOf Y φ (f₁ - f₂) = 0 := by
    rw [map_sub, h, sub_self]
  funext i
  have hz := hzero (f₁ - f₂) hsub i
  rw [Pi.sub_apply, sub_eq_zero] at hz
  exact hz

theorem ELinOf_surjective (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
    (BorelCohomologyRing Y ℂ)) :
    Function.Surjective (ELinOf Y φ) := by
  intro p
  refine ⟨fun i => mvPolynomialBoolEquiv
    (p.sum fun k h => Polynomial.monomial k (φ.repr h i)), ?_⟩
  apply Polynomial.ext
  intro k
  rw [ELinOf_apply_coeff Y φ _ k]
  simp only [AlgEquiv.symm_apply_apply]
  have hcoeff : ∀ i,
      (p.sum fun k h => Polynomial.monomial k (φ.repr h i)).coeff k = φ.repr (p.coeff k) i := by
    intro i
    rw [Polynomial.coeff_sum, Polynomial.sum_def]
    show ∑ x ∈ p.support, (Polynomial.monomial x (φ.repr (p.coeff x) i)).coeff k
      = φ.repr (p.coeff k) i
    have h₀ : ∀ b ∈ p.support, b ≠ k →
        (Polynomial.monomial b (φ.repr (p.coeff b) i)).coeff k = 0 :=
      fun b _ hb => by rw [Polynomial.coeff_monomial_apply, if_neg hb]
    have h₁ : k ∉ p.support →
        (Polynomial.monomial k (φ.repr (p.coeff k) i)).coeff k = 0 :=
      fun hk => by
        have hpc : p.coeff k = 0 := (Polynomial.notMem_support_iff).mp hk
        simp [hpc, map_zero φ.repr]
    calc ∑ x ∈ p.support, (Polynomial.monomial x (φ.repr (p.coeff x) i)).coeff k
        = (Polynomial.monomial k (φ.repr (p.coeff k) i)).coeff k :=
          Finset.sum_eq_single k h₀ h₁
      _ = φ.repr (p.coeff k) i := Polynomial.coeff_monomial_same k _
  rw [Finset.sum_congr rfl (fun i _ => by rw [hcoeff i])]
  exact Module.Basis.sum_repr φ (p.coeff k)

/-- Injectivity of the denominator-one map on polynomial Borel loops, from a homogeneous
`(Polynomial ℂ)`-basis of Borel cohomology. The basis coefficients of a loop are polynomials
in `λ`; clearing denominators does not change whether a coefficient vanishes. -/
theorem borelLoopToRational_injective_of_basis (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {L : ℕ} :
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    Module.Basis (Fin (L + 1)) (Polynomial ℂ) H →
      Function.Injective (borelLoopToRational Y) := by
  intro _ basis p₁ p₂ h
  have hinj := ELinOf_injective Y basis
  have hsurj := ELinOf_surjective Y basis
  have hD_le : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ,
      p.IsHomogeneous n} ≤ nonZeroDivisors (MvPolynomial Bool ℂ) := by
    apply Submonoid.closure_le.mpr
    rintro s ⟨hs0, -⟩
    exact mem_nonZeroDivisors_of_ne_zero hs0
  have hinjL : Function.Injective (algebraMap (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ)) :=
    IsLocalization.injective (HomogeneousParameterLocalization ℂ) hD_le
  set E := LinearEquiv.ofBijective (ELinOf Y basis) ⟨hinj, hsurj⟩ with hE
  set b : Module.Basis (Fin (L + 1)) (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) :=
    Module.Basis.ofEquivFun E.symm with hb
  have hb_tmul : ∀ (p₁ p₂ : BorelLoopCohomologyRing Y ℂ),
      borelLoopToRational Y p₁ = borelLoopToRational Y p₂ →
      ∀ i, b.repr p₁ i = b.repr p₂ i := by
    intro p₁ p₂ h i
    rw [borelLoopToRational_apply Y, borelLoopToRational_apply Y] at h
    have h1 := congrArg ((b.baseChange (HomogeneousParameterLocalization ℂ)).repr) h
    rw [Module.Basis.baseChange_repr_one_tmul,
      Module.Basis.baseChange_repr_one_tmul] at h1
    have h2 := congrArg (fun v : Fin (L + 1) →₀ HomogeneousParameterLocalization ℂ => v i) h1
    rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply] at h2
    exact hinjL h2
  have hp : p₁ = p₂ := by
    have hrepr : b.repr p₁ = b.repr p₂ := by
      apply Finsupp.ext
      intro i
      exact hb_tmul p₁ p₂ h i
    have e := congrArg (fun v : Fin (L + 1) →₀ MvPolynomial Bool ℂ => b.repr.symm v) hrepr
    rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at e
  exact hp

/-- The denominator-one inclusion detects the polynomial degree filtration: if the image of a
polynomial Borel loop lands in the localized degree-`w` piece, the loop already had
total degree `w`. -/
theorem borelLoopToRational_mem_piece_of_mem_localized (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {L : ℕ} :
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    Module.Basis (Fin (L + 1)) (Polynomial ℂ) H →
      ∀ (w : ℤ) (p : BorelLoopCohomologyRing Y ℂ),
        borelLoopToRational Y p ∈ localizedBorelLoopDegree Y ℂ w →
        p ∈ (borelLoopIntegerGrading (R := ℂ) Y).piece w := by
  intro _ basis w p hp
  classical
  letI := DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree Y ℂ)
    (localizedBorelLoopDegree_isInternal Y ℂ)
  set dec := DirectSum.decompose (borelLoopIntegerGrading (R := ℂ) Y).piece p with hdec
  rw [← DirectSum.sum_support_decompose (borelLoopIntegerGrading (R := ℂ) Y).piece p]
  apply Submodule.sum_mem
  intro u hu
  rcases eq_or_ne u w with rfl | hne
  · exact (dec u).2
  · exfalso
    have hpsum : borelLoopToRational Y p =
        ∑ v ∈ dec.support, borelLoopToRational Y (dec v : BorelLoopCohomologyRing Y ℂ) := by
      have h := congrArg (borelLoopToRational Y)
        (DirectSum.sum_support_decompose (borelLoopIntegerGrading (R := ℂ) Y).piece p).symm
      rw [map_sum] at h
      exact h
    have hmem : ∀ v, borelLoopToRational Y (dec v : BorelLoopCohomologyRing Y ℂ)
        ∈ localizedBorelLoopDegree Y ℂ v := by
      intro v
      have hv := (borelLoopLocalization_preservesDegree Y v) (dec v).2
      show borelLoopToRational Y (dec v : BorelLoopCohomologyRing Y ℂ)
        ∈ localizedBorelLoopDegree Y ℂ v
      exact hv
    have h_key : DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
        (borelLoopToRational Y p) u =
          ⟨borelLoopToRational Y (dec u : BorelLoopCohomologyRing Y ℂ), hmem u⟩ := by
      rw [hpsum, DirectSum.decompose_sum, DirectSum.sum_apply]
      rw [Finset.sum_eq_single u
        (fun b _ hb => Subtype.ext (DirectSum.decompose_of_mem_ne _ (hmem b) hb))
        (fun hu' => by
          have hdu : dec u = 0 := by
            by_contra hne0
            exact hu' ((DFinsupp.mem_support_iff (f := dec)).mpr hne0)
          have hdu0 : (dec u : BorelLoopCohomologyRing Y ℂ) = 0 := by
            rw [hdu]
            exact ZeroMemClass.coe_zero _
          have h0 : (DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
              (borelLoopToRational Y (dec u : BorelLoopCohomologyRing Y ℂ))) u = 0 := by
            rw [hdu0, map_zero, DirectSum.decompose_zero, DirectSum.zero_apply]
          exact h0)]
      apply Subtype.ext
      rw [Subtype.coe_mk]
      exact DirectSum.decompose_of_mem_same _ (hmem u)
    have hzero : (dec u : BorelLoopCohomologyRing Y ℂ) = 0 := by
      have h1 : (DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
          (borelLoopToRational Y p) u : LocalizedBorelLoopCohomology Y ℂ) = 0 :=
        DirectSum.decompose_of_mem_ne _ hp (fun h => hne h.symm)
      have hcoe := congrArg Subtype.val h_key
      rw [Subtype.coe_mk] at hcoe
      rw [hcoe] at h1
      have h1' : borelLoopToRational Y (dec u : BorelLoopCohomologyRing Y ℂ)
          = borelLoopToRational Y 0 := h1.trans (map_zero _).symm
      exact borelLoopToRational_injective_of_basis Y basis h1'
    have hdu : dec u = 0 := Subtype.ext hzero
    exact (DFinsupp.mem_support_iff (f := dec)).mp hu hdu

/-- The canonical map from the equivariant quantum module to its homogeneous parameter
localization is injective, from a homogeneous `(Polynomial ℂ)`-basis of Borel cohomology. -/
theorem masterQuantumCarrierToLocalization_injective
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
    Module.Basis (Fin (L + 1)) (Polynomial ℂ) H →
      Function.Injective (masterQuantumCarrierToLocalization X I g ω degree) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro _ basis x₁ x₂ h
  apply gradedNovikovBulkCoeff_ext ℂ (BorelLoopCohomologyRing F[X, I] ℂ)
    (borelLoopIntegerGrading (R := ℂ) F[X, I]) D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω]
    (equivariantBulkDegree degree)
  intro q mb
  have hcoeff := congrArg (gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω]
    (equivariantBulkDegree degree) q mb) h
  have h1 := gradedNovikovBulkMap_coeff (borelLoopIntegerGrading (R := ℂ) F[X, I])
    Grading[X, I] D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω]
    (equivariantBulkDegree degree)
    (borelLoopToRational F[X, I])
    (borelLoopLocalization_preservesDegree F[X, I]) x₁ q mb
  have h2 := gradedNovikovBulkMap_coeff (borelLoopIntegerGrading (R := ℂ) F[X, I])
    Grading[X, I] D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω]
    (equivariantBulkDegree degree)
    (borelLoopToRational F[X, I])
    (borelLoopLocalization_preservesDegree F[X, I]) x₂ q mb
  rw [masterQuantumCarrierToLocalization_eq X I g ω degree,
    rationalBulkLatticeInclusion_eq_map] at hcoeff
  have hcoeff' := h1.symm.trans (hcoeff.trans h2)
  exact borelLoopToRational_injective_of_basis F[X, I] basis hcoeff'

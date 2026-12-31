module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.degree_two_central
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_slide
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Multiplying a localized loop by a constant class that commutes with every class multiplies
the coefficients of its expansion at infinity. -/
private theorem expansion_const_mul (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (c : BorelCohomologyRing Z ℂ) (hc : ∀ x, c * x = x * c)
    {v : LocalizedBorelLoopCohomology Z ℂ} {a : ℤ → BorelCohomologyRing Z ℂ}
    (h : BorelLoopExpansionAtInfinity Z ℂ v a) :
    BorelLoopExpansionAtInfinity Z ℂ
      (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) * v)
      (fun i => c * a i) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff Z ℂ v a).1 h
  refine (borelLoopExpansionAtInfinity_iff Z ℂ _ _).2
    ⟨⟨N, fun i hi => by rw [hN i hi, mul_zero]⟩, s, Polynomial.C c * p, hinj, ?_, fun i => ?_⟩
  · rw [hv, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · have h1 : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Z ℂ)) s.val).sum
        (fun j e => e * (c * a (i - j))) =
        c * ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Z ℂ)) s.val).sum
          (fun j e => e * a (i - j)) := by
      rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← hc, mul_assoc]
    rw [h1, hconv i]
    split_ifs
    · rw [Polynomial.coeff_C_mul]
    · rw [mul_zero]

/-- A linear map over the localized parameters which commutes with multiplication by a central
constant class on constant loops of pure Borel classes commutes with it everywhere. -/
private theorem map_const_mul_of_constant (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z]
    (K : LocalizedBorelLoopCohomology Z ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology Z ℂ) (c : BorelCohomologyRing Z ℂ) (hc : ∀ x, c * x = x * c)
    (hK : ∀ (a : BorelCohomologyRing Z ℂ) (n : ℕ), (∀ q ≠ n, a q = 0) →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (c * a)) =
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
          K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a))
    (v : LocalizedBorelLoopCohomology Z ℂ) :
    K (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) * v) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) * K v := by
  classical
  haveI : IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology Z ℂ) :=
    inferInstanceAs (IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (HomogeneousParameterLocalization ℂ ⊗[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Z ℂ))
  have hmul : ∀ a : BorelCohomologyRing Z ℂ,
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c :
        LocalizedBorelLoopCohomology Z ℂ) *
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (c * a) := by
    intro a
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Polynomial.C_mul]
  have hconst : ∀ a : BorelCohomologyRing Z ℂ,
      K (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a)) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
        K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => rw [Polynomial.C_0, TensorProduct.tmul_zero, mul_zero, map_zero, mul_zero]
    | of n x =>
      rw [hmul]
      exact hK _ n fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
    | add a b ha hb =>
      rw [Polynomial.C_add, TensorProduct.tmul_add, mul_add, map_add, map_add, mul_add, ha, hb]
  have hmon : ∀ (i : ℕ) (b : BorelCohomologyRing Z ℂ),
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.monomial i b :
        LocalizedBorelLoopCohomology Z ℂ) =
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false ^ i)) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C b) := by
    intro i b
    rw [IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul, Algebra.smul_def, map_pow,
      borelLoopAlgebra_algebraMap_X_false, Polynomial.X_pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
  have hloop : ∀ p : BorelLoopCohomologyRing Z ℂ,
      K (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p)) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
        K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [TensorProduct.tmul_add, mul_add, map_add, map_add, mul_add, hp, hq]
    | monomial i b =>
      rw [hmon, mul_smul_comm, map_smul, map_smul, mul_smul_comm, hconst]
  induction v using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  | tmul t p =>
    have h1 : (t ⊗ₜ[MvPolynomial Bool ℂ] p : LocalizedBorelLoopCohomology Z ℂ) =
        t • ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p :
          LocalizedBorelLoopCohomology Z ℂ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, mul_smul_comm, map_smul, map_smul, mul_smul_comm, hloop]

/-- The insertions `a, w₁, …, w_r, y`. -/
private def slideMarks {H : Type} (w : List H) (a y : H) : Fin (w.length + 2) → H :=
  Fin.cons (α := fun _ => H) a (Fin.snoc (α := fun _ => H) w.get y)

private theorem slideMarks_update {H : Type} (w : List H) (a a' y y' : H) :
    Function.update (Function.update (slideMarks w a y) 0 a') (Fin.last (w.length + 1)) y' =
      slideMarks w a' y' := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.update_of_ne (Fin.last_pos).ne, Function.update_self]
    rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, Function.update_self]
      unfold slideMarks
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    · have h1 : (Fin.castSucc k).succ ≠ Fin.last (w.length + 1) := by
        rw [← Fin.succ_last]
        exact fun h => (Fin.castSucc_lt_last k).ne (Fin.succ_injective _ h)
      rw [Function.update_of_ne h1, Function.update_of_ne (Fin.succ_ne_zero _)]
      unfold slideMarks
      rw [Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem slideMarks_get {H : Type} (w : List H) (a y : H)
    (h : w.length + 2 = ((a :: w) ++ [y]).length) (i : Fin (w.length + 2)) :
    slideMarks w a y i = ((a :: w) ++ [y]).get (Fin.cast h i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · unfold slideMarks
    rw [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last]
      simp
    · rw [Fin.snoc_castSucc]
      simp

/-- A sign moves past left multiplication in an algebra over the ring of the sign. -/
private theorem neg_one_pow_smul_mul {R A : Type*} [CommRing R] [Ring A] [Module R A] (e : ℕ)
    (c x : A) : (-1 : R) ^ e • (c * x) = c * ((-1 : R) ^ e • x) := by
  rcases neg_one_pow_eq_or R e with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, neg_one_smul, neg_one_smul, mul_neg]

/-- A descendant value only depends on the marked insertions up to renaming of the index type. -/
private theorem value_cast (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n n' : ℕ} (h : n = n')
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (v' : Fin n' → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (e : Fin n → ℕ) (e' : Fin n' → ℕ)
    (hv : ∀ i, v i = v' (Fin.cast h i)) (he : ∀ i, e i = e' (Fin.cast h i)) (p : Polynomial ℂ) :
    IsGeometricBorelDescendantValue Y n d v e p ↔
      IsGeometricBorelDescendantValue Y n' d v' e' p := by
  subst h
  obtain rfl : v = v' := funext hv
  obtain rfl : e = e' := funext he
  exact Iff.rfl

/-- A polynomial with the geometric value of a descendant integral is determined by it. -/
private theorem value_unique (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ} {d : effectiveNumericalCurveClasses Y.structureMap}
    {v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ} {a : Fin n → ℕ} {p q : Polynomial ℂ}
    (hp : IsGeometricBorelDescendantValue Y n d v a p)
    (hq : IsGeometricBorelDescendantValue Y n d v a q) : p = q := by
  obtain ⟨⟨s, m, c, h⟩, -⟩ := hp
  have he : Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ) (p - q) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact h.trans (hq.2 s m c).symm
  by_contra hne
  obtain ⟨r, hr⟩ := Polynomial.support_nonempty.2 (sub_ne_zero.2 hne)
  refine aeval_borelLambda_punit_component_ne_zero _ r (Polynomial.mem_support_iff.1 hr) ?_
  rw [he]
  rfl

variable (Y B : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  [ModObj (T).X B.over] [MulAction ℂˣ (ComplexPoint B.over)] [ContinuousSMul ℂˣ (ComplexPoint B.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
  (actionB : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint B.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint B.over),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
  (f : Y.over ⟶ B.over) [IsProper f.left] (hbase : f.left ≫ B.structureMap = Y.structureMap)
  (hfT : IsModHom (T).X f)
  (hf : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
    Point.continuousMap f (t • y) = t • Point.continuousMap f y)

include action actionB hfT in
/-- Moving a contracted class from the first mark to the last mark of a descendant covector, and
from the first to the second argument of the pairing. -/
private theorem contracted_correlator
    (B' : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hin : GeometricBorelFundamentalSolutionInputs Y B' cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (u : BorelCohomologyRing (ComplexPoint B.over) ℂ) (hu : ∀ q, q ≠ 2 → u q = 0) :
    let c := borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u
    (∀ x y, B' (c * x) y = B' x (c * y)) ∧
      ∀ k (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (w : List _) y,
        cor d k ((c * a) :: w) y = cor d k (a :: w) (c * y) := by
  intro c
  constructor
  · intro x y
    have hd0 : properNumericalCurvePushforward f.left hbase
        (0 : effectiveNumericalCurveClasses Y.structureMap).val = 0 := map_zero _
    have h := isGeometricBorelDescendantValue_contracted_slide Y B action actionB f hbase hfT hf 3 0 hd0 u hu
      ![x, y, 1] (fun _ => 0) 0 1 (by decide) x y (B' (c * x) y) (by
        have hv : Function.update (Function.update ![x, y, 1] 0 (c * x)) 1 y =
            ![c * x, y, 1] := by
          funext i
          fin_cases i <;> rfl
        rw [hv]
        exact hin.1 (c * x) y)
    have hv : Function.update (Function.update ![x, y, 1] 0 x) 1 (c * y) = ![x, c * y, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv] at h
    exact value_unique Y h (hin.1 x (c * y))
  · intro k a w y
    have hval : ∀ (a y : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ),
        IsGeometricBorelDescendantValue Y (w.length + 2) d (slideMarks w a y)
            (fun i => if i.val = w.length + 1 then k else 0) p ↔
          IsGeometricBorelDescendantValue Y ((a :: w) ++ [y]).length d ((a :: w) ++ [y]).get
            (fun i => if i.val = (a :: w).length then k else 0) p := by
      intro a y p
      have hlen : w.length + 2 = ((a :: w) ++ [y]).length := by simp
      exact value_cast Y hlen d (slideMarks w a y) ((a :: w) ++ [y]).get
        (fun i => if i.val = w.length + 1 then k else 0)
        (fun i => if i.val = (a :: w).length then k else 0)
        (slideMarks_get w a y hlen) (fun _ => rfl) p
    have h := isGeometricBorelDescendantValue_contracted_slide Y B action actionB f hbase hfT hf (w.length + 2) d
      hd u hu (slideMarks w a y) (fun i => if i.val = w.length + 1 then k else 0) 0
      (Fin.last (w.length + 1)) (Fin.last_pos).ne a y (cor d k ((c * a) :: w) y) (by
        rw [slideMarks_update]
        exact (hval (c * a) y _).2 (hin.2 d k ((c * a) :: w) y))
    rw [slideMarks_update] at h
    exact value_unique Y ((hval a (c * y) _).1 h) (hin.2 d k (a :: w) (c * y))

variable {J : Type} [LinearOrder J] (degree : J → ℕ) (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

include actionB hfT in
/-- Let `f : Y → B` be an equivariant map of smooth projective varieties and `d` a curve class
contracted by `f`. The coefficient of `Q^d` of the equivariant fundamental solution of `Y`
commutes with multiplication by the pullback of a degree-two class of `B`. -/
@[blueprint "equivariant_fundamental_solution_coefficient_contracted_mul"]
theorem equivariantFundamentalSolutionCoefficient_contracted_mul
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (u : BorelCohomologyRing (ComplexPoint B.over) ℂ) (hu : ∀ q, q ≠ 2 → u q = 0)
    (v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    let c := borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u
    equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk d m
        (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) * v) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C c) *
        equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk d m v := by
  classical
  intro c
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2,
      c = DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)) 2 c₂ := by
    refine ⟨_, (congrArg _ (eq_of_component_eq_zero u 2 hu)).trans
      (borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap f) hf 2 (u 2))⟩
  have hc2 : ∀ q, q ≠ 2 → c q = 0 := by
    intro q hq
    rw [hc₂]
    exact DirectSum.of_eq_of_ne _ _ _ hq
  have hcc : ∀ x, c * x = x * c := fun x =>
    borelCohomologyRing_degree_two_central _ ℂ c x hc2
  refine map_const_mul_of_constant _ _ c hcc (fun a n ha => ?_) v
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨⟨P, cor, hin⟩, hall⟩ :=
    (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m _).1
      (equivariantFundamentalSolutionCoefficient_atInfinity Y action degree bulk hbulk d m)
  obtain ⟨hP, hcor⟩ := contracted_correlator Y B action actionB f hbase hfT hf P cor hin d hd u hu
  have hca : ∀ q ≠ n + 2, (c * a) q = 0 := by
    intro q hq
    rw [hc₂, eq_of_component_eq_zero a n ha, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ fun h => hq (h.trans (Nat.add_comm 2 n))
  have hpar : decide ((n + 2) % 2 = 1) = decide (n % 2 = 1) := by
    rw [Nat.add_mod_right]
  refine borelLoopExpansionAtInfinity_eq_of_same _ _ (hall P cor hin (c * a) (n + 2) hca) ?_
  have hrhs := expansion_const_mul _ c hcc (hall P cor hin a n ha)
  convert hrhs using 2 with i
  rw [hpar]
  by_cases hi : i ≤ 0
  swap
  · rw [if_neg hi, if_neg hi, mul_zero]
  rw [if_pos hi, if_pos hi]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j := ⟨_, rfl⟩
  rw [hj]
  cases j with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    split_ifs
    · rfl
    · rw [mul_zero]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    split_ifs with h0
    · rw [mul_zero]
    all_goals
      have hmain : P.symm (descendantBulkCoefficient (fun j => decide (degree j % 2 = 1)) m
            fun word => cor d k ((c * a) :: word.map bulk)) =
          c * P.symm (descendantBulkCoefficient (fun j => decide (degree j % 2 = 1)) m
            fun word => cor d k (a :: word.map bulk)) := by
        rw [LinearEquiv.symm_apply_eq]
        refine LinearMap.ext fun y => ?_
        rw [hP, LinearEquiv.apply_symm_apply, descendantBulkCoefficient_apply,
          descendantBulkCoefficient_apply]
        congr 1
        funext word
        exact hcor k a (word.map bulk) y
      rw [hmain]
      exact neg_one_pow_smul_mul _ _ _

end HodgeAtoms

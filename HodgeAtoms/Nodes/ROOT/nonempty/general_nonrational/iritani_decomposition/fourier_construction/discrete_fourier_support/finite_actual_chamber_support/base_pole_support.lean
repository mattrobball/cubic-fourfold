module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_chamber_pole
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure
public import Other.AlgebraicGeometry.ComplexPoint.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A negative multiplier vanishes at zero. The translation index determines
the pole independently of the length of the multiplier. -/
theorem basePoleOfNegativeMultiplier (X : Over (Spec (CommRingCat.of ℂ))) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    let FX := ComplexPoint X
    let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X c) →
      ∀ (w : LocalizedBorelLoopCohomology FX ℂ) (k : ℤ), k < 0 →
      ∀ (j : ℤ) (value : ModeValue),
        RegularFixedDivisorKirwanValue FX 0
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
            units k).1.1 * localizedBorelTranslate FX (fun _ _ => rfl) (-j) w) value →
        value ≠ 0 →
        HasPoleAlongHomogeneousParameter FX
          (MvPolynomial.X true + (-(j : ℂ)) • MvPolynomial.X false) w := by
  classical
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
    trivialTorusAction_continuousSMul (ComplexPoint X)
  intro FX ModeValue units hunits w k hk j value hreg hne
  let A := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
  have hnil : IsNilpotent (0 : Subalgebra.center ℂ A) :=
    ⟨1, by simp⟩
  let T1 : A := LaurentPolynomial.T (1 : ℤ)
  let lin : ℤ → Polynomial A := fun c =>
    -Polynomial.X + Polynomial.C ((c : ℂ) • T1)
  let L : List ℤ := (Finset.Ioc k 0).toList
  let mult : Polynomial A := (L.map lin).prod
  have h0mem : (0 : ℤ) ∈ Finset.Ioc k 0 := Finset.mem_Ioc.mpr ⟨hk, le_rfl⟩
  have h0L : (0 : ℤ) ∈ L := Finset.mem_toList.mpr h0mem
  have eval_mul_central : ∀ (p q : Polynomial A) (x : A),
      (∀ a : A, Commute a x) →
      (p * q).eval x = p.eval x * q.eval x := by
    intro p q x hx
    change (p * q).eval₂ (RingHom.id A) x =
      p.eval₂ (RingHom.id A) x * q.eval₂ (RingHom.id A) x
    exact Polynomial.eval₂_mul_noncomm (f := RingHom.id A) (p := p) (q := q) (x := x)
      (fun k => hx (q.coeff k))
  have heval_list : ∀ (l : List (Polynomial A)) (x : A),
      (∀ a : A, Commute a x) →
      (l.prod).eval x = (l.map (fun p => p.eval x)).prod := by
    intro l x hx
    induction l with
    | nil => simp
    | cons p t ih =>
        rw [List.prod_cons, eval_mul_central p t.prod x hx, List.map_cons,
          List.prod_cons, ih]
  have hmult_eval : mult.eval (0 : A) = 0 := by
    dsimp only [mult]
    rw [heval_list _ _ (fun a => Commute.zero_right a)]
    refine List.prod_eq_zero ?_
    refine List.mem_map.mpr ⟨lin 0, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨0, h0L, rfl⟩
    · simp [lin]
  let ev := fixedDivisorBorelLaurentEvaluation FX
  let lam := localizedLambda FX
  have hcomm : ∀ a : A, Commute (ev a) lam := by
    intro a
    change Commute (ev a) (localizedLambda FX)
    rw [localizedLambda_def FX]
    exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ) (ev a)).symm
  let theta : Polynomial A →+* LocalizedBorelLoopCohomology FX ℂ :=
    Polynomial.eval₂RingHom' ev lam hcomm
  have htheta_apply : ∀ P : Polynomial A,
      theta P = P.eval₂ ev lam := fun _ => rfl
  have htheta_list : ∀ (l : List (Polynomial A)),
      theta l.prod = (l.map theta).prod := by
    intro l
    induction l with
    | nil => simp
    | cons p t ih =>
        rw [List.prod_cons, map_mul, List.map_cons, List.prod_cons, ih]
  have hprod_vals : ∀ (l : List (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      ((l.prod : (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ) :
          Subring.center (LocalizedBorelLoopCohomology FX ℂ)).val =
        (l.map (fun u => u.val.val)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons u t ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons]
        have hmul : (((u * t.prod :
            (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ) :
            Subring.center (LocalizedBorelLoopCohomology FX ℂ)).val) =
            u.val.val * ((t.prod :
              (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ) :
              Subring.center (LocalizedBorelLoopCohomology FX ℂ)).val := by
          rw [Units.val_mul]
          rfl
        rw [hmul, ih]
  have hT1 : ev T1 = localizedZ FX := by
    change (fixedDivisorBorelLaurentEvaluation FX) (LaurentPolynomial.T ((1 : ℕ) : ℤ)) =
      localizedZ FX
    rw [(fixedDivisorBorelLaurentEvaluation_spec FX).2.2 1]
    rw [pow_one]
    exact (localizedZ_def FX).symm
  have hfactor : ∀ c : ℤ,
      (lin c).eval₂ ev lam = masterNormalFactorX X c := by
    intro c
    rw [masterNormalFactorX_def]
    dsimp [lin]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_neg, Polynomial.eval₂_X,
      fixedDivisorBorelLaurentEvaluation_smul FX (c : ℂ) T1, hT1]
    abel
  have list_prod_congr : ∀ {l : List ℤ}
      {f g : ℤ → LocalizedBorelLoopCohomology FX ℂ},
      (∀ c ∈ l, f c = g c) → (l.map f).prod = (l.map g).prod := by
    intro l f g h
    induction l with
    | nil => simp
    | cons c t ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [h c (by simp), ih (fun c hc => h c (by simp [hc]))]
  have hprod_units_list :
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) units k).1.1 =
        (L.map (fun c => (units c).val.val)).prod := by
    letI : CommMonoid ((Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ) :=
      (Units.instCommGroupUnits (α := Subring.center
        (LocalizedBorelLoopCohomology FX ℂ))).toCommMonoid
    have hprodU : (∏ c ∈ Finset.Ioc k 0, units c) =
        iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) units k := by
      symm
      simp [iritaniChernMultiplier, hk]
    have hmap_units : (L.map units).prod = ∏ c ∈ Finset.Ioc k 0, units c := by
      dsimp [L]
      rw [Finset.prod_map_toList]
    calc (iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) units k).1.1
        = ((∏ c ∈ Finset.Ioc k 0, units c :
            (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ) :
            Subring.center (LocalizedBorelLoopCohomology FX ℂ)).val := by rw [hprodU]
      _ = ((L.map units).prod :
            (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ).val.val := by rw [hmap_units]
      _ = (L.map (fun c => (units c).val.val)).prod := by
            simpa [List.map_map, Function.comp_def] using
              hprod_vals (L.map units)
  have hmult_eq : mult.eval₂ ev lam =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) units k).1.1 := by
    rw [← htheta_apply mult, hprod_units_list]
    calc theta mult
        = (L.map fun c => theta (lin c)).prod := by
            dsimp [mult]
            simpa [List.map_map, Function.comp_def] using htheta_list (List.map lin L)
      _ = (L.map fun c => (units c).val.val).prod := by
            apply list_prod_congr
            intro c hc
            rw [htheta_apply]
            exact (hfactor c).trans (hunits c).symm
  have hreg' : RegularFixedDivisorKirwanValue FX 0
      ((mult.eval₂ ev lam) *
        localizedBorelTranslate FX (fun _ _ => rfl) (-j) w) value := by
    rw [hmult_eq]
    exact hreg
  exact hasPoleAlongHomogeneousParameter_of_regular_value
    FX w j (0 : Subalgebra.center ℂ A) hnil mult hmult_eval value hreg' hne

/-- A nonzero regular fixed-divisor Kirwan value at the zero center class,
of the shifted base mode, forces a pole of the restricted coefficient along
the negative-shift homogeneous parameter `λ + (-k) z`. -/
theorem basePoleSupport
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (_g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let FX := ComplexPoint X.over
    let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X.over c) →
      ∀ (w : LocalizedBorelLoopCohomology FX ℂ) (k : ℤ), k < 0 →
      ∀ value : ModeValue,
        RegularFixedDivisorKirwanValue FX 0
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
            units k).1.1 * localizedBorelTranslate FX (fun _ _ => rfl) (-k) w) value →
        value ≠ 0 →
        HasPoleAlongHomogeneousParameter FX
          (MvPolynomial.X true + ((-k).toNat : ℂ) • MvPolynomial.X false) w := by
  classical
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro FX ModeValue units hunits w k hk value hreg hne
  have hpole := basePoleOfNegativeMultiplier X.over units hunits w k hk k value hreg hne
  have hcast : (-(k : ℂ)) = ((-k).toNat : ℂ) := by
    have h : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have h' : (((-k).toNat : ℕ) : ℂ) = ((-k : ℤ) : ℂ) := by
      exact_mod_cast h
    rw [h', Int.cast_neg]
  rwa [hcast] at hpole

end HodgeAtoms

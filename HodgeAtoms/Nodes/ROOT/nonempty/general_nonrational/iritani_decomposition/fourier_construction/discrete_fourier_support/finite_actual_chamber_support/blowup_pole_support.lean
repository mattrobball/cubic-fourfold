module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.iritani_chern_multiplier_from_cutoff
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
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
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- A nonzero regular fixed-divisor Kirwan value of the shifted blowup mode forces a pole of the
restricted coefficient along the negative-shift homogeneous parameter. -/
theorem blowupPoleSupport
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let FXt := ComplexPoint Bl[X.over,I]
    let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorXt X.over I g c) →
      ∀ (exceptional : Subalgebra.center ℂ ModeValue),
        exceptional.val = LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) :
            OrdinaryCohomologyRing FXt ℂ) →
        ∀ (w : LocalizedBorelLoopCohomology FXt ℂ) (k : ℤ), k < 0 →
        ∀ value : ModeValue,
          RegularFixedDivisorKirwanValue FXt exceptional
            ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ))
              units k).1.1 * localizedBorelTranslate FXt (fun _ _ => rfl) (-k) w) value →
          value ≠ 0 →
          HasPoleAlongHomogeneousParameter FXt
            (MvPolynomial.X true + ((-k).toNat : ℂ) • MvPolynomial.X false) w := by
  classical
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  intro FXt ModeValue units hunits exceptional hexceptional w k hk value hreg hne
  let A := LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)
  let Dclass : OrdinaryCohomologyRing FXt ℂ :=
    DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  have hnil : IsNilpotent exceptional := by
    obtain ⟨-, hDnil⟩ := masterExceptionalClass_central_nilpotent X.over I g
    obtain ⟨N, hN⟩ := hDnil.map
      (LaurentPolynomial.C : OrdinaryCohomologyRing FXt ℂ →+*
        LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))
    refine ⟨N, ?_⟩
    apply Subtype.ext
    have hval : (exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) =
        LaurentPolynomial.C Dclass := hexceptional
    have hpow : ((exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) ^ N) =
        (LaurentPolynomial.C Dclass) ^ N := by rw [hval]
    rw [show ((exceptional : Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))) ^ N).val =
      (exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) ^ N from rfl, hpow]
    exact hN
  let T1 : A := LaurentPolynomial.T (1 : ℤ)
  let lin : ℤ → Polynomial A := fun c =>
    Polynomial.X + Polynomial.C ((c : ℂ) • T1 - exceptional.val)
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
  have hexc_central : ∀ a : A, Commute a exceptional.val := by
    intro a
    exact Subalgebra.mem_center_iff.mp exceptional.2 a
  have hmult_eval : mult.eval exceptional.val = 0 := by
    dsimp only [mult]
    rw [heval_list _ _ hexc_central]
    refine List.prod_eq_zero ?_
    refine List.mem_map.mpr ⟨lin 0, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨0, h0L, rfl⟩
    · simp [lin]
  let ev := fixedDivisorBorelLaurentEvaluation FXt
  let lam := localizedLambda FXt
  have hcomm : ∀ a : A, Commute (ev a) lam := by
    intro a
    change Commute (ev a) (localizedLambda FXt)
    rw [localizedLambda_def FXt]
    exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ) (ev a)).symm
  let theta : Polynomial A →+* LocalizedBorelLoopCohomology FXt ℂ :=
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
  have hprod_vals : ∀ (l : List (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      ((l.prod : (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ) :
          Subring.center (LocalizedBorelLoopCohomology FXt ℂ)).val =
        (l.map (fun u => u.val.val)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons u t ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons]
        have hmul : (((u * t.prod :
            (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ) :
            Subring.center (LocalizedBorelLoopCohomology FXt ℂ)).val) =
            u.val.val * ((t.prod :
              (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ) :
              Subring.center (LocalizedBorelLoopCohomology FXt ℂ)).val := by
          rw [Units.val_mul]
          rfl
        rw [hmul, ih]
  have hT1 : ev T1 = localizedZ FXt := by
    change (fixedDivisorBorelLaurentEvaluation FXt) (LaurentPolynomial.T ((1 : ℕ) : ℤ)) =
      localizedZ FXt
    rw [(fixedDivisorBorelLaurentEvaluation_spec FXt).2.2 1]
    rw [pow_one]
    exact (localizedZ_def FXt).symm
  have hD : ev exceptional.val = embedOrdinaryToLocalized FXt Dclass := by
    rw [hexceptional, (fixedDivisorBorelLaurentEvaluation_spec FXt).1]
  have hfactor : ∀ c : ℤ,
      (lin c).eval₂ ev lam = masterNormalFactorXt X.over I g c := by
    intro c
    have hmf := (embedOrdinaryToLocalized_spec).2.2 X.over I g c
    dsimp [Dclass] at hmf ⊢
    rw [show masterNormalFactorXt X.over I g c =
        - embedOrdinaryToLocalized FXt Dclass + lam + (c : ℂ) • localizedZ FXt from hmf]
    dsimp [lin]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_sub, fixedDivisorBorelLaurentEvaluation_smul FXt (c : ℂ) T1, hT1, hD]
    abel
  have list_prod_congr : ∀ {l : List ℤ}
      {f g : ℤ → LocalizedBorelLoopCohomology FXt ℂ},
      (∀ c ∈ l, f c = g c) → (l.map f).prod = (l.map g).prod := by
    intro l f g h
    induction l with
    | nil => simp
    | cons c t ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [h c (by simp), ih (fun c hc => h c (by simp [hc]))]
  have hprod_units_list :
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ)) units k).1.1 =
        (L.map (fun c => (units c).val.val)).prod := by
    letI : CommMonoid ((Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ) :=
      (Units.instCommGroupUnits (α := Subring.center
        (LocalizedBorelLoopCohomology FXt ℂ))).toCommMonoid
    have hprodU : (∏ c ∈ Finset.Ioc k 0, units c) =
        iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ)) units k := by
      symm
      simp [iritaniChernMultiplier, hk]
    have hmap_units : (L.map units).prod = ∏ c ∈ Finset.Ioc k 0, units c := by
      dsimp [L]
      rw [Finset.prod_map_toList]
    calc (iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ)) units k).1.1
        = ((∏ c ∈ Finset.Ioc k 0, units c :
            (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ) :
            Subring.center (LocalizedBorelLoopCohomology FXt ℂ)).val := by rw [hprodU]
      _ = ((L.map units).prod :
            (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ).val.val := by rw [hmap_units]
      _ = (L.map (fun c => (units c).val.val)).prod := by
            simpa [List.map_map, Function.comp_def] using
              hprod_vals (L.map units)
  have hmult_eq : mult.eval₂ ev lam =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ)) units k).1.1 := by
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
  have hreg' : RegularFixedDivisorKirwanValue FXt exceptional
      ((mult.eval₂ ev lam) *
        localizedBorelTranslate FXt (fun _ _ => rfl) (-k) w) value := by
    rw [hmult_eq]
    exact hreg
  have hpole := hasPoleAlongHomogeneousParameter_of_regular_value
    FXt w k exceptional hnil mult hmult_eval value hreg' hne
  have hcast : (-(k : ℂ)) = ((-k).toNat : ℂ) := by
    have h : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have h' : (((-k).toNat : ℕ) : ℂ) = ((-k : ℤ) : ℂ) := by
      exact_mod_cast h
    rw [h', Int.cast_neg]
  rwa [hcast] at hpole

end HodgeAtoms

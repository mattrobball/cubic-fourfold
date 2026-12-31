module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.seidel_space.seidelFibreModObj_loopTorusCocharacter_eq
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfection
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.one_parameter_pullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_pairing_transport
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Algebra.MvPolynomial.Funext

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "PP" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [hMul : MulAction ℂˣ (ComplexPoint Y.over)]
    [hCont : ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The invariants of a fibre of the Seidel bundle with constant insertions are the equivariant
invariants of the variety, read in the twisted weight. -/
@[blueprint "HodgeAtoms.seidel_fibre_constant_value"]
theorem seidel_fibre_constant_value (k : ℤ) (action : IsRankOneTorusAction Y) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (x : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d x (fun _ => 0) p) :
    (letI := seidelFibreModObj k Y
     letI := seidelFibreAction k (ComplexPoint Y.over)
     letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
     torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) n d
      (fun i => seidelFibrePullback k (ComplexPoint Y.over) (x i))) =
    Polynomial.aeval (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : PP) p := by
  classical
  let F := ComplexPoint Y.over
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)).X Y.over := seidelFibreModObj k Y
  letI : MulAction (Bool → ℂˣ) F := seidelFibreAction k F
  letI : ContinuousSMul (Bool → ℂˣ) F := seidelFibreAction_continuousSMul k F
  have hmod : ∀ t : ℤ,
      @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _ (loopTorusCocharacter (1 + k * t) t).hom.hom
          _ Y.over (seidelFibreModObj k Y) =
        (inferInstance : ModObj (T₁).X Y.over) := by
    intro t
    rw [seidelFibreModObj_loopTorusCocharacter_eq k (1 + k * t) t Y,
      show (1 : ℤ) + k * t - k * t = 1 by ring]
    exact seidelFibreModObj_zero_loopTorusCocharacter_eq t Y
  have hact : ∀ t : ℤ,
      (@loopCocharacterAction (1 + k * t) t F _ (seidelFibreAction k F) : MulAction ℂˣ F) =
        (inferInstance : MulAction ℂˣ F) := by
    intro t
    apply MulAction.ext
    funext s x
    change @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul
        (seidelFibreCharacter k (loopCocharacter (1 + k * t) t s)) x =
      @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul s x
    have h := DFunLike.congr_fun (seidelFibreCharacter_comp_loopCocharacter k (1 + k * t) t) s
    simp only [MonoidHom.comp_apply, zpowGroupHom_apply] at h
    rw [show (1 : ℤ) + k * t - k * t = 1 by ring, zpow_one] at h
    rw [h]
  have hins : ∀ (a b : ℤ) (h1 : a - k * b = 1), ∀ u : BorelCohomologyRing F ℂ,
      castBorel (show @loopCocharacterAction a b F _ (seidelFibreAction k F) =
          (inferInstance : MulAction ℂˣ F) from by
        apply MulAction.ext
        funext s x
        change @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul
            (seidelFibreCharacter k (loopCocharacter a b s)) x =
          @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul s x
        have h := DFunLike.congr_fun (seidelFibreCharacter_comp_loopCocharacter k a b) s
        simp only [MonoidHom.comp_apply, zpowGroupHom_apply] at h
        rw [h1, zpow_one] at h
        rw [h])
        (@loopCocharacterAction_continuousSMul a b F _ (seidelFibreAction k F)
          (seidelFibreAction_continuousSMul k F))
        (inferInstance : ContinuousSMul ℂˣ F)
        (@torusBorelOneParameterRestriction a b F _ (seidelFibreAction k F)
          (seidelFibreAction_continuousSMul k F) (seidelFibrePullback k F u)) = u := by
    intro a b h1 u
    have hA : @loopCocharacterAction a b F _
        (@seidelFibreAction k F (inferInstance : MulAction ℂˣ F)) =
        (inferInstance : MulAction ℂˣ F) := by
      apply MulAction.ext
      funext t x
      change @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul
          (seidelFibreCharacter k (loopCocharacter a b t)) x =
        @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul t x
      have h := DFunLike.congr_fun (seidelFibreCharacter_comp_loopCocharacter k a b) t
      simp only [MonoidHom.comp_apply, zpowGroupHom_apply] at h
      rw [h1, zpow_one] at h
      rw [h]
    let A0 : MulAction (Bool → ℂˣ) F := @seidelFibreAction k F (inferInstance : MulAction ℂˣ F)
    let c0 : ContinuousSMul (Bool → ℂˣ) F :=
      @seidelFibreAction_continuousSMul k F _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F)
    let A_loop : MulAction ℂˣ F := @loopCocharacterAction a b F _ A0
    let c_loop : ContinuousSMul ℂˣ F := @loopCocharacterAction_continuousSMul a b F _ A0 c0
    let mMul : MulAction ℂˣ F := hMul
    let cMul : ContinuousSMul ℂˣ F := hCont
    let cUnitOrig : @ContinuousSMul (Unit → ℂˣ) F
        (@unitTorusAction F (inferInstance : MulAction ℂˣ F)).toSMul _ _ :=
      unitAction_continuousSMul F (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F)
    let cUnitLoop : @ContinuousSMul (Unit → ℂˣ) F
        (@unitTorusAction F A_loop).toSMul _ _ :=
      unitAction_continuousSMul F A_loop c_loop
    let Uo := (@unitTorusBorelComparison_existsUnique F _ (inferInstance : MulAction ℂˣ F)
      (inferInstance : ContinuousSMul ℂˣ F)).choose
    let Uloop := (@unitTorusBorelComparison_existsUnique F _ A_loop c_loop).choose
    let x0 := @torusBorelOneParameterRestriction a b F _ A0 c0
      (@seidelFibrePullback k F _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F) u)
    change @castBorel F _ A_loop (inferInstance : MulAction ℂˣ F) hA c_loop
      (inferInstance : ContinuousSMul ℂˣ F) x0 = u
    apply Uo.injective
    have hrestrict := @torusBorelOneParameterRestriction_apply a b F _ A0 c0
      (@seidelFibrePullback k F _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F) u)
    let φ_seidel : (Bool → ℂˣ) →* (Unit → ℂˣ) :=
      MonoidHom.pi fun _ : Unit => seidelFibreCharacter k
    let φ_loop : (Unit → ℂˣ) →* (Bool → ℂˣ) :=
      (loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
    let PB_loop := @torusBorelPullback Unit Bool F F _ (@unitTorusAction F A_loop) _ A0
      _ _ cUnitLoop c0 φ_loop ((loopCocharacter_continuous a b).comp (continuous_apply ()))
      (ContinuousMap.id F) (fun _ _ => rfl)
    let PB_seidel := @torusBorelPullback Bool Unit F F _ A0 _
      (@unitTorusAction F (inferInstance : MulAction ℂˣ F))
      _ _ c0 cUnitOrig φ_seidel
      (continuous_pi fun _ : Unit => seidelFibreCharacter_continuous k)
      (ContinuousMap.id F) (fun _ _ => rfl)
    have hseidel : @seidelFibrePullback k F _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F) u = PB_seidel (Uo.toAlgHom u) := by
      letI : MulAction (Bool → ℂˣ) F := A0
      letI : ContinuousSMul (Bool → ℂˣ) F := c0
      change (@borelToTorusPullback Bool F F _ _ A0 c0 _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F)
        (seidelFibreCharacter k) (seidelFibreCharacter_continuous k)
        (ContinuousMap.id F)
        (fun t y => by
          show @SMul.smul (Bool → ℂˣ) F A0.toSMul t y =
            @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul
              (seidelFibreCharacter k t) y
          rfl)) u = PB_seidel (Uo.toAlgHom u)
      rw [@borelToTorusPullback_eq Bool F _ _ A0 c0 F _ (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F)
        (seidelFibreCharacter k) (seidelFibreCharacter_continuous k)
        (ContinuousMap.id F)
        (fun t y => by
          show @SMul.smul (Bool → ℂˣ) F A0.toSMul t y =
            @SMul.smul ℂˣ F (inferInstance : MulAction ℂˣ F).toSMul
              (seidelFibreCharacter k t) y
          rfl)]
      rfl
    have hUx : Uloop.toAlgHom x0 = PB_loop (@seidelFibrePullback k F _
        (inferInstance : MulAction ℂˣ F) (inferInstance : ContinuousSMul ℂˣ F) u) := by
      change Uloop (@torusBorelOneParameterRestriction a b F _ A0 c0
        (@seidelFibrePullback k F _ (inferInstance : MulAction ℂˣ F)
          (inferInstance : ContinuousSMul ℂˣ F) u)) = _
      rw [hrestrict]
      change Uloop (Uloop.symm (PB_loop (@seidelFibrePullback k F _
        (inferInstance : MulAction ℂˣ F) (inferInstance : ContinuousSMul ℂˣ F) u))) = _
      exact Uloop.apply_symm_apply _
    have hcast_tb : ∀ {AA BB : MulAction (Unit → ℂˣ) F} (h : AA = BB)
        (cA : @ContinuousSMul (Unit → ℂˣ) F AA.toSMul _ _)
        (cB : @ContinuousSMul (Unit → ℂˣ) F BB.toSMul _ _)
        (x : @torusBorelCohomology Unit F _ BB),
        @castTorusBorel Unit F _ AA BB h
          (@torusBorelPullback Unit Unit F F _ AA _ BB _ _ cA cB
            (MonoidHom.id (Unit → ℂˣ)) continuous_id (ContinuousMap.id F)
            (fun t y => by cases h; rfl) x) = x := by
      intro AA BB h cA cB x
      cases h
      have hc : cA = cB := Subsingleton.elim cA cB
      subst hc
      rw [castTorusBorel_refl]
      simpa using congrFun (congrArg DFunLike.coe (@torusBorelPullback_id Unit F _ _ AA cA)) x
    let hUnit : (@unitTorusAction F A_loop) =
        (@unitTorusAction F (inferInstance : MulAction ℂˣ F)) :=
      congrArg (fun act : MulAction ℂˣ F => @unitTorusAction F act) hA
    have hφ : φ_seidel.comp φ_loop = MonoidHom.id (Unit → ℂˣ) := by
      apply MonoidHom.ext
      intro t
      funext s
      change seidelFibreCharacter k (loopCocharacter a b (t ())) = t ()
      have h := DFunLike.congr_fun (seidelFibreCharacter_comp_loopCocharacter k a b) (t ())
      simpa only [MonoidHom.comp_apply, zpowGroupHom_apply, h1, zpow_one] using h
    have hPBcomp_raw := @torusBorelPullback_comp Unit Bool Unit F F F
      _ _ _ _ (@unitTorusAction F A_loop) cUnitLoop _ A0 c0
      _ (@unitTorusAction F (inferInstance : MulAction ℂˣ F)) cUnitOrig
      φ_loop ((loopCocharacter_continuous a b).comp (continuous_apply ()))
      φ_seidel (continuous_pi fun _ : Unit => seidelFibreCharacter_continuous k)
      (ContinuousMap.id F) (fun _ _ => rfl) (ContinuousMap.id F) (fun _ _ => rfl)
      (fun _ _ => rfl)
    let PB_id := @torusBorelPullback Unit Unit F F _ (@unitTorusAction F A_loop) _
      (@unitTorusAction F (inferInstance : MulAction ℂˣ F)) _ _ cUnitLoop cUnitOrig
      (MonoidHom.id (Unit → ℂˣ)) continuous_id (ContinuousMap.id F)
      (fun t y => by
        exact congrFun (congrArg (fun act : MulAction ℂˣ F =>
          fun z => @SMul.smul ℂˣ F act.toSMul (t ()) z) hA) y)
    have hPB_id_eq : @torusBorelPullback Unit Unit F F _ (@unitTorusAction F A_loop) _
        (@unitTorusAction F (inferInstance : MulAction ℂˣ F)) _ _ cUnitLoop cUnitOrig
        (φ_seidel.comp φ_loop) ((continuous_pi fun _ : Unit =>
          seidelFibreCharacter_continuous k).comp
          ((loopCocharacter_continuous a b).comp (continuous_apply ())))
        (ContinuousMap.id F) (fun _ _ => rfl) = PB_id := by
      exact @torusBorelPullback_congr_congr Unit Unit F F _ _ _
        (@unitTorusAction F A_loop) cUnitLoop _
        (@unitTorusAction F (inferInstance : MulAction ℂˣ F)) cUnitOrig
        (φ_seidel.comp φ_loop) (MonoidHom.id (Unit → ℂˣ)) hφ
        ((continuous_pi fun _ : Unit => seidelFibreCharacter_continuous k).comp
          ((loopCocharacter_continuous a b).comp (continuous_apply ()))) continuous_id
        (ContinuousMap.id F) (fun _ _ => rfl)
        (fun t y => by
          exact congrFun (congrArg (fun act : MulAction ℂˣ F =>
            fun z => @SMul.smul ℂˣ F act.toSMul (t ()) z) hA) y)
    have hPBcomp : PB_loop.comp PB_seidel = PB_id := by
      rw [← hPBcomp_raw]
      exact hPB_id_eq
    calc
      Uo (castBorel hA c_loop (inferInstance : ContinuousSMul ℂˣ F) x0)
          = castTorusBorel hUnit (Uloop.toAlgHom x0) :=
            (@unitTorusBorelComparison_castBorel F _ A_loop
              (inferInstance : MulAction ℂˣ F) hA c_loop
              (inferInstance : ContinuousSMul ℂˣ F) x0).symm
      _ = castTorusBorel hUnit (PB_loop (@seidelFibrePullback k F _
            (inferInstance : MulAction ℂˣ F) (inferInstance : ContinuousSMul ℂˣ F) u)) := by
            rw [hUx]
      _ = castTorusBorel hUnit (PB_loop (PB_seidel (Uo.toAlgHom u))) := by rw [hseidel]
      _ = castTorusBorel hUnit (PB_id (Uo.toAlgHom u)) := by
            rw [← hPBcomp]; rfl
      _ = Uo.toAlgHom u := hcast_tb hUnit cUnitLoop cUnitOrig (Uo.toAlgHom u)
  set P : MvPolynomial Bool ℂ := torusGromovWitten Y
    (seidelFibre_isLoopTorusAction_public k Y action) n d
    (fun i => seidelFibrePullback k F (x i)) with hPdef
  set Q : MvPolynomial Bool ℂ := Polynomial.aeval
    (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false) p with hQdef
  have hPeq : ∀ t : ℤ,
      MvPolynomial.aeval (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) P = p := by
    intro t
    have hloop : IsLoopTorusAction Y := seidelFibre_isLoopTorusAction_public k Y action
    have hval := isTorusGromovWittenValue_torusGromovWitten Y hloop n d
      (fun i => seidelFibrePullback k F (x i))
    have hPloop : @IsGeometricBorelDescendantValue Y
        (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
          (loopTorusCocharacter (1 + k * t) t).hom.hom _ Y.over (seidelFibreModObj k Y))
        (@loopCocharacterAction (1 + k * t) t F _ (seidelFibreAction k F))
        (@loopCocharacterAction_continuousSMul (1 + k * t) t F _
          (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F))
        n d (fun i => @torusBorelOneParameterRestriction (1 + k * t) t F _
          (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
          (seidelFibrePullback k F (x i)))
        (fun _ => 0)
        (MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) P) :=
      (isTorusGromovWittenValue_iff Y n d _ P).mp hval (1 + k * t) t
    have hcast : @IsGeometricBorelDescendantValue Y
        (inferInstance : ModObj (T₁).X Y.over) (inferInstance : MulAction ℂˣ F)
        (inferInstance : ContinuousSMul ℂˣ F)
        n d x (fun _ => 0)
        (MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) P) :=
      isGeometricBorelDescendantValue_cast (hmod t) (hact t)
        (fun i => hins (1 + k * t) t (by ring) (x i)) hPloop
    exact geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective
      n d x (fun _ => 0) _ _ hcast hp
  have hQeq : ∀ t : ℤ,
      MvPolynomial.aeval (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) Q = p := by
    intro t
    have hcomp : (MvPolynomial.aeval (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X)).comp
        (Polynomial.aeval (MvPolynomial.X true -
          MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) =
        Polynomial.aeval (MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X)
          (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) := by
      apply Polynomial.algHom_ext
      simp
    have hfx : MvPolynomial.aeval (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X)
        (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false) =
        Polynomial.X := by
      have hA : (((1 + k * t) : ℤ) : ℂ) = 1 + (k : ℂ) * ((t : ℤ) : ℂ) := by
        push_cast
        ring
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        ← Polynomial.C_eq_algebraMap, Bool.false_eq_true, ite_true, ite_false]
      rw [hA]
      simp only [Polynomial.C_add, Polynomial.C_mul, map_one]
      ring
    have hid : Polynomial.aeval (R := ℂ) (Polynomial.X : Polynomial ℂ) =
        AlgHom.id ℂ (Polynomial ℂ) := by
      apply Polynomial.algHom_ext
      simp
    calc MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) Q
        = Polynomial.aeval (MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X)
          (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) p :=
          DFunLike.congr_fun hcomp p
      _ = Polynomial.aeval (Polynomial.X : Polynomial ℂ) p := by rw [hfx]
      _ = p := by rw [hid]; rfl
  have hR0 : ∀ (t : ℤ) (c : ℂ),
      MvPolynomial.eval (fun i : Bool => if i then (((1 + k * t) : ℤ) : ℂ) * c
        else ((t : ℤ) : ℂ) * c) (P - Q) = 0 := by
    intro t c
    have hsub : MvPolynomial.aeval (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) (P - Q) = 0 := by
      rw [map_sub, hPeq t, hQeq t, sub_self]
    have hb := congrArg (fun q : Polynomial ℂ => Polynomial.eval c q) hsub
    simp only [Polynomial.eval_zero] at hb
    have hmap : (fun i : Bool =>
        if i then Polynomial.C (((1 + k * t) : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C ((t : ℤ) : ℂ) * Polynomial.X) =
        (fun i : Bool => Polynomial.C 0 +
          Polynomial.C (if i then (((1 + k * t) : ℤ) : ℂ) else ((t : ℤ) : ℂ)) *
            Polynomial.X) := by
      funext i
      cases i <;> simp
    rw [hmap] at hb
    rw [MvPolynomial.eval_aeval_C_add_C_mul_X] at hb
    have hpoint : (fun _ : Bool => (0 : ℂ)) +
        c • (fun i : Bool => if i then (((1 + k * t) : ℤ) : ℂ) else ((t : ℤ) : ℂ)) =
        (fun i : Bool => if i then (((1 + k * t) : ℤ) : ℂ) * c
          else ((t : ℤ) : ℂ) * c) := by
      funext i
      cases i <;> simp [mul_comm]
    rw [hpoint] at hb
    exact hb
  have hpoints : ∀ z : Bool → ℂ, MvPolynomial.eval z (P - Q) = 0 := by
    intro z
    by_cases hc0 : z true - (k : ℂ) * z false = 0
    · by_cases hy : z false = 0
      · have hxt : z true = 0 := by
          rw [sub_eq_zero.mp hc0, hy, mul_zero]
        have hz : z = (fun i : Bool => if i then (((1 + k * (0 : ℤ)) : ℤ) : ℂ) * 0
            else ((0 : ℤ) : ℂ) * 0) := by
          funext i
          cases i <;> simp [hy, hxt]
        rw [hz]
        exact hR0 0 0
      · have hxt : z true = (k : ℂ) * z false := sub_eq_zero.mp hc0
        let N := (P - Q).totalDegree
        let w : Bool → ℂ := fun i => if i then 1 else 0
        let Tset : Finset ℂ := (Finset.range (N + 1)).image
          (fun u : ℕ => z false / ((u : ℂ) + 1))
        have hcard : (P - Q).totalDegree < Tset.card := by
          rw [Finset.card_image_of_injOn]
          · simp [N]
          · intro a _ b _ hab
            have ha0 : ((a : ℂ) + 1) ≠ 0 := by
              have hcast : ((a : ℂ) + 1) = ((a + 1 : ℕ) : ℂ) := by push_cast; ring
              rw [hcast]
              exact_mod_cast Nat.succ_ne_zero a
            have hb0 : ((b : ℂ) + 1) ≠ 0 := by
              have hcast : ((b : ℂ) + 1) = ((b + 1 : ℕ) : ℂ) := by push_cast; ring
              rw [hcast]
              exact_mod_cast Nat.succ_ne_zero b
            rw [div_eq_div_iff ha0 hb0] at hab
            have h1 : ((b : ℂ) + 1) = ((a : ℂ) + 1) := mul_left_cancel₀ hy hab
            have h2 : (b : ℂ) = (a : ℂ) := add_right_cancel h1
            exact_mod_cast h2.symm
        have hzero : ∀ s ∈ Tset, MvPolynomial.eval (z + s • w) (P - Q) = 0 := by
          intro s hs
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
          have hu1 : ((u : ℂ) + 1) ≠ 0 := by
            have hcast : ((u : ℂ) + 1) = ((u + 1 : ℕ) : ℂ) := by push_cast; ring
            rw [hcast]
            exact_mod_cast Nat.succ_ne_zero u
          have hpt := hR0 ((u : ℤ) + 1) (z false / (((u : ℤ) + 1) : ℂ))
          have hpoint : z + (z false / ((u : ℂ) + 1)) • w =
              (fun i : Bool => if i then (((1 + k * ((u : ℤ) + 1)) : ℤ) : ℂ) *
                  (z false / (((u : ℤ) + 1) : ℂ))
                else (((u : ℤ) + 1 : ℤ) : ℂ) * (z false / (((u : ℤ) + 1) : ℂ))) := by
            funext i
            cases i
            · show z false + (z false / ((u : ℂ) + 1)) * 0 =
                (((u : ℤ) + 1 : ℤ) : ℂ) * (z false / (((u : ℤ) + 1) : ℂ))
              have hcast : (((u : ℤ) + 1 : ℤ) : ℂ) = (u : ℂ) + 1 := by push_cast; ring
              have hcast' : (((u : ℤ) + 1) : ℂ) = (u : ℂ) + 1 := by push_cast; ring
              rw [hcast, hcast', mul_zero, add_zero, ← mul_div_assoc,
                mul_div_cancel_left₀ _ hu1]
            · show z true + (z false / ((u : ℂ) + 1)) * 1 =
                (((1 + k * ((u : ℤ) + 1)) : ℤ) : ℂ) *
                  (z false / (((u : ℤ) + 1) : ℂ))
              have hcast1 : (((1 + k * ((u : ℤ) + 1)) : ℤ) : ℂ) =
                  1 + (k : ℂ) * ((u : ℂ) + 1) := by push_cast; ring
              have hcast2 : (((u : ℤ) + 1) : ℂ) = (u : ℂ) + 1 := by push_cast; ring
              rw [hxt, hcast1, hcast2]
              field_simp
              ring
          rw [hpoint]
          exact hpt
        have hlineall := MvPolynomial.eval_eq_zero_of_eval_eq_zero_on_line
          (P - Q) z w Tset hcard hzero
        have h0 := hlineall 0
        simpa using h0
    · let c0 : ℂ := z true - (k : ℂ) * z false
      have hc0' : c0 ≠ 0 := hc0
      let N := (P - Q).totalDegree
      let w : Bool → ℂ := fun i => if i then (k : ℂ) else 1
      let Tset : Finset ℂ := (Finset.range (N + 1)).image
        (fun u : ℕ => (u : ℂ) * c0 - z false)
      have hcard : (P - Q).totalDegree < Tset.card := by
        rw [Finset.card_image_of_injOn]
        · simp [N]
        · intro a _ b _ hab
          have h1 : (a : ℂ) * c0 = (b : ℂ) * c0 := by linear_combination hab
          have h2 : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ hc0' h1
          exact_mod_cast h2
      have hzero : ∀ s ∈ Tset, MvPolynomial.eval (z + s • w) (P - Q) = 0 := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
        have hpt := hR0 (u : ℤ) c0
        have hpoint : z + ((u : ℂ) * c0 - z false) • w =
            (fun i : Bool => if i then (((1 + k * (u : ℤ)) : ℤ) : ℂ) * c0
              else ((u : ℤ) : ℂ) * c0) := by
          funext i
          cases i
          · show z false + ((u : ℂ) * c0 - z false) * 1 = ((u : ℤ) : ℂ) * c0
            simp only [Int.cast_natCast]
            ring
          · show z true + ((u : ℂ) * c0 - z false) * (k : ℂ) =
              (((1 + k * (u : ℤ)) : ℤ) : ℂ) * c0
            have hcast1 : (((1 + k * (u : ℤ)) : ℤ) : ℂ) =
                1 + (k : ℂ) * (u : ℂ) := by
              push_cast
              ring
            rw [hcast1]
            show z true + ((u : ℂ) * (z true - (k : ℂ) * z false) - z false) * (k : ℂ) =
              (1 + (k : ℂ) * (u : ℂ)) * (z true - (k : ℂ) * z false)
            ring
        rw [hpoint]
        exact hpt
      have hlineall := MvPolynomial.eval_eq_zero_of_eval_eq_zero_on_line
        (P - Q) z w Tset hcard hzero
      have h0 := hlineall 0
      simpa using h0
  have hRzero : P - Q = 0 := by
    apply MvPolynomial.funext_set (s := fun _ : Bool => Set.univ)
    · intro i
      exact Set.infinite_univ
    · intro z _
      simp [hpoints z]
  exact sub_eq_zero.mp hRzero

end HodgeAtoms

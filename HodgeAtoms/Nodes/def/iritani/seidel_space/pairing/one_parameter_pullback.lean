module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfection
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_loop_restriction_instances
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_pairing_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem torusBorelPullback_congr_congr {I K Y Z : Type} [Finite I] [Finite K]
    [TopologicalSpace Y] [MulAction (I → ℂˣ) Y] [ContinuousSMul (I → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (K → ℂˣ) Z] [ContinuousSMul (K → ℂˣ) Z]
    (φ ψ : (I → ℂˣ) →* (K → ℂˣ)) (h : φ = ψ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (f : C(Y, Z)) (hf1 : ∀ t y, f (t • y) = φ t • f y)
    (hf2 : ∀ t y, f (t • y) = ψ t • f y) :
    @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ f hf1 =
    @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ ψ hψ f hf2 := by
  subst h
  rfl

theorem torusBorelOneParameterRestriction_one_comp_seidelFibrePullback (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [hMul : MulAction ℂˣ (ComplexPoint Y.over)]
    [hCont : ContinuousSMul ℂˣ (ComplexPoint Y.over)] (b : ℤ) :
    let F := ComplexPoint Y.over
    let A0 : MulAction (Bool → ℂˣ) F := @seidelFibreAction 0 F hMul
    let c0 : ContinuousSMul (Bool → ℂˣ) F := @seidelFibreAction_continuousSMul 0 F _ hMul hCont
    let A_loop : MulAction ℂˣ F := @loopCocharacterAction 1 b F _ A0
    let c_loop : ContinuousSMul ℂˣ F := @loopCocharacterAction_continuousSMul 1 b F _ A0 c0
    let hA : A_loop = hMul := by
      apply MulAction.ext
      funext t x
      change @SMul.smul ℂˣ F hMul.toSMul (seidelFibreCharacter 0 (loopCocharacter 1 b t)) x =
        @SMul.smul ℂˣ F hMul.toSMul t x
      have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter 1 b) t
      simp only [MonoidHom.comp_apply, zpowGroupHom_apply, zpow_one] at h
      rw [h]
    ∀ u : @BorelCohomologyRing (ComplexPoint Y.over) _ hMul hCont ℂ _,
    @castBorel (ComplexPoint Y.over) _ A_loop hMul hA c_loop hCont
      (@torusBorelOneParameterRestriction 1 b (ComplexPoint Y.over) _ A0 c0
        (@seidelFibrePullback 0 (ComplexPoint Y.over) _ hMul hCont u)) = u := by
  let F := ComplexPoint Y.over
  let A0 : MulAction (Bool → ℂˣ) F := @seidelFibreAction 0 F hMul
  let c0 : ContinuousSMul (Bool → ℂˣ) F := @seidelFibreAction_continuousSMul 0 F _ hMul hCont
  let A_loop : MulAction ℂˣ F := @loopCocharacterAction 1 b F _ A0
  let c_loop : ContinuousSMul ℂˣ F := @loopCocharacterAction_continuousSMul 1 b F _ A0 c0
  have hA : A_loop = hMul := by
    apply MulAction.ext
    funext t x
    change @SMul.smul ℂˣ F hMul.toSMul (seidelFibreCharacter 0 (loopCocharacter 1 b t)) x =
      @SMul.smul ℂˣ F hMul.toSMul t x
    have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter 1 b) t
    simp only [MonoidHom.comp_apply, zpowGroupHom_apply, zpow_one] at h
    rw [h]
  dsimp only
  intro u
  let cUnitOrig : @ContinuousSMul (Unit → ℂˣ) F
      (@unitTorusAction F hMul).toSMul _ _ :=
    unitAction_continuousSMul F hMul hCont
  let cUnitLoop : @ContinuousSMul (Unit → ℂˣ) F
      (@unitTorusAction F A_loop).toSMul _ _ :=
    unitAction_continuousSMul F A_loop c_loop
  let Uo := (@unitTorusBorelComparison_existsUnique F _ hMul hCont).choose
  let Uloop := (@unitTorusBorelComparison_existsUnique F _ A_loop c_loop).choose
  let x0 := @torusBorelOneParameterRestriction 1 b F _ A0 c0
    (@seidelFibrePullback 0 F _ hMul hCont u)
  change @castBorel F _ A_loop hMul hA c_loop hCont x0 = u
  apply Uo.injective
  have hrestrict := @torusBorelOneParameterRestriction_apply 1 b F _ A0 c0
    (@seidelFibrePullback 0 F _ hMul hCont u)
  let φ_seidel : (Bool → ℂˣ) →* (Unit → ℂˣ) :=
    MonoidHom.pi fun _ : Unit => seidelFibreCharacter 0
  let φ_loop : (Unit → ℂˣ) →* (Bool → ℂˣ) :=
    (loopCocharacter 1 b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
  let PB_loop := @torusBorelPullback Unit Bool F F _ (@unitTorusAction F A_loop) _ A0
    _ _ cUnitLoop c0 φ_loop ((loopCocharacter_continuous 1 b).comp (continuous_apply ()))
    (ContinuousMap.id F) (fun _ _ => rfl)
  let PB_seidel := @torusBorelPullback Bool Unit F F _ A0 _ (@unitTorusAction F hMul)
    _ _ c0 cUnitOrig φ_seidel
    (continuous_pi fun _ : Unit => seidelFibreCharacter_continuous 0)
    (ContinuousMap.id F) (fun _ _ => rfl)
  have hseidel : @seidelFibrePullback 0 F _ hMul hCont u = PB_seidel (Uo.toAlgHom u) := by
    letI : MulAction (Bool → ℂˣ) F := A0
    letI : ContinuousSMul (Bool → ℂˣ) F := c0
    change (@borelToTorusPullback Bool F F _ _ A0 c0 _ hMul hCont
      (seidelFibreCharacter 0) (seidelFibreCharacter_continuous 0)
      (ContinuousMap.id F)
      (fun t y => by
        show @SMul.smul (Bool → ℂˣ) F A0.toSMul t y =
          @SMul.smul ℂˣ F hMul.toSMul (seidelFibreCharacter 0 t) y
        rfl)) u = PB_seidel (Uo.toAlgHom u)
    rw [@borelToTorusPullback_eq Bool F _ _ A0 c0 F _ hMul hCont
      (seidelFibreCharacter 0) (seidelFibreCharacter_continuous 0)
      (ContinuousMap.id F)
      (fun t y => by
        show @SMul.smul (Bool → ℂˣ) F A0.toSMul t y =
          @SMul.smul ℂˣ F hMul.toSMul (seidelFibreCharacter 0 t) y
        rfl)]
    rfl
  have hUx : Uloop.toAlgHom x0 = PB_loop (@seidelFibrePullback 0 F _ hMul hCont u) := by
    change Uloop (@torusBorelOneParameterRestriction 1 b F _ A0 c0
      (@seidelFibrePullback 0 F _ hMul hCont u)) = _
    rw [hrestrict]
    change Uloop (Uloop.symm (PB_loop (@seidelFibrePullback 0 F _ hMul hCont u))) = _
    exact Uloop.apply_symm_apply _
  have hcast_tb : ∀ {A B : MulAction (Unit → ℂˣ) F} (h : A = B)
      (cA : @ContinuousSMul (Unit → ℂˣ) F A.toSMul _ _)
      (cB : @ContinuousSMul (Unit → ℂˣ) F B.toSMul _ _)
      (x : @torusBorelCohomology Unit F _ B),
      @castTorusBorel Unit F _ A B h
        (@torusBorelPullback Unit Unit F F _ A _ B _ _ cA cB
          (MonoidHom.id (Unit → ℂˣ)) continuous_id (ContinuousMap.id F)
          (fun t y => by cases h; rfl) x) = x := by
    intro A B h cA cB x
    cases h
    have hc : cA = cB := Subsingleton.elim cA cB
    subst hc
    rw [castTorusBorel_refl]
    simpa using congrFun (congrArg DFunLike.coe (@torusBorelPullback_id Unit F _ _ A cA)) x
  let hUnit : (@unitTorusAction F A_loop) = (@unitTorusAction F hMul) :=
    congrArg (fun act : MulAction ℂˣ F => @unitTorusAction F act) hA
  have hφ : φ_seidel.comp φ_loop = MonoidHom.id (Unit → ℂˣ) := by
    apply MonoidHom.ext
    intro t
    funext s
    change seidelFibreCharacter 0 (loopCocharacter 1 b (t ())) = t ()
    have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter 1 b) (t ())
    simpa only [MonoidHom.comp_apply, zpowGroupHom_apply, zpow_one] using h
  have hPBcomp_raw := @torusBorelPullback_comp Unit Bool Unit F F F
    _ _ _ _ (@unitTorusAction F A_loop) cUnitLoop _ A0 c0 _ (@unitTorusAction F hMul) cUnitOrig
    φ_loop ((loopCocharacter_continuous 1 b).comp (continuous_apply ()))
    φ_seidel (continuous_pi fun _ : Unit => seidelFibreCharacter_continuous 0)
    (ContinuousMap.id F) (fun _ _ => rfl) (ContinuousMap.id F) (fun _ _ => rfl)
    (fun _ _ => rfl)
  let PB_id := @torusBorelPullback Unit Unit F F _ (@unitTorusAction F A_loop) _
    (@unitTorusAction F hMul) _ _ cUnitLoop cUnitOrig
    (MonoidHom.id (Unit → ℂˣ)) continuous_id (ContinuousMap.id F)
    (fun t y => by
      exact congrFun (congrArg (fun act : MulAction ℂˣ F =>
        fun z => @SMul.smul ℂˣ F act.toSMul (t ()) z) hA) y)
  have hPB_id_eq : @torusBorelPullback Unit Unit F F _ (@unitTorusAction F A_loop) _
      (@unitTorusAction F hMul) _ _ cUnitLoop cUnitOrig
      (φ_seidel.comp φ_loop) ((continuous_pi fun _ : Unit => seidelFibreCharacter_continuous 0).comp
        ((loopCocharacter_continuous 1 b).comp (continuous_apply ())))
      (ContinuousMap.id F) (fun _ _ => rfl) = PB_id := by
    exact @torusBorelPullback_congr_congr Unit Unit F F _ _ _
      (@unitTorusAction F A_loop) cUnitLoop _ (@unitTorusAction F hMul) cUnitOrig
      (φ_seidel.comp φ_loop) (MonoidHom.id (Unit → ℂˣ)) hφ
      ((continuous_pi fun _ : Unit => seidelFibreCharacter_continuous 0).comp
        ((loopCocharacter_continuous 1 b).comp (continuous_apply ()))) continuous_id
      (ContinuousMap.id F) (fun _ _ => rfl)
      (fun t y => by
        exact congrFun (congrArg (fun act : MulAction ℂˣ F =>
          fun z => @SMul.smul ℂˣ F act.toSMul (t ()) z) hA) y)
  have hPBcomp : PB_loop.comp PB_seidel = PB_id := by
    rw [← hPBcomp_raw]
    exact hPB_id_eq
  calc
    Uo (castBorel hA c_loop hCont x0)
        = castTorusBorel hUnit (Uloop.toAlgHom x0) :=
          (@unitTorusBorelComparison_castBorel F _ A_loop hMul hA c_loop hCont x0).symm
    _ = castTorusBorel hUnit (PB_loop (@seidelFibrePullback 0 F _ hMul hCont u)) := by rw [hUx]
    _ = castTorusBorel hUnit (PB_loop (PB_seidel (Uo.toAlgHom u))) := by rw [hseidel]
    _ = castTorusBorel hUnit (PB_id (Uo.toAlgHom u)) := by
          rw [← hPBcomp]; rfl
    _ = Uo.toAlgHom u := hcast_tb hUnit cUnitLoop cUnitOrig (Uo.toAlgHom u)

end HodgeAtoms

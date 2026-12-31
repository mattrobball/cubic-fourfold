module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_loop_restriction_instances
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift_aeval.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelFibreCharacter_zero_shear
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
public import HodgeAtoms.Nodes.«change».geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "T2" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool)

/-- The action of `ℂˣ` on the `k`-th Seidel fibre through the one-parameter subgroup
`(s^a, s^b)`. -/
abbrev seidelLoopAction (k a b : ℤ) (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] :
    MulAction ℂˣ F :=
  @loopCocharacterAction a b F _ (seidelFibreAction k F)

/-- The induced one-coordinate torus action for the one-parameter subgroup
`(s^a, s^b)` on the `k`-th Seidel fibre. -/
abbrev seidelLoopUnitAction (k a b : ℤ) (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] :
    MulAction (Unit → ℂˣ) F :=
  @unitTorusAction F (seidelLoopAction k a b F)

/-- The canonical continuous structure on the one-coordinate torus action induced from a
continuous `ℂˣ`-action. -/
lemma unitAction_continuousSMul (F : Type) [TopologicalSpace F] (A : MulAction ℂˣ F)
    (cA : @ContinuousSMul ℂˣ F A.toSMul _ _) :
    @ContinuousSMul (Unit → ℂˣ) F (@unitTorusAction F A).toSMul _ _ := by
  letI : MulAction ℂˣ F := A
  letI : ContinuousSMul ℂˣ F := cA
  letI : MulAction (Unit → ℂˣ) F := @unitTorusAction F A
  exact ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩

/-- Continuous structure of the loop action on the `k`-th Seidel fibre. -/
abbrev seidelLoopCont (k a b : ℤ) (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    @ContinuousSMul ℂˣ F (seidelLoopAction k a b F).toSMul _ _ :=
  @loopCocharacterAction_continuousSMul a b F _ (seidelFibreAction k F)
    (seidelFibreAction_continuousSMul k F)

/-- Continuous structure of the induced one-coordinate torus action. -/
abbrev seidelLoopUnitCont (k a b : ℤ) (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    @ContinuousSMul (Unit → ℂˣ) F (seidelLoopUnitAction k a b F).toSMul _ _ :=
  unitAction_continuousSMul F (seidelLoopAction k a b F) (seidelLoopCont k a b F)

lemma loopCocharacter_shear_comp (k a b : ℤ) :
    (seidelTorusShear k).comp (loopCocharacter a b) =
      loopCocharacter (a - k * b) b := by
  apply MonoidHom.ext
  intro t
  funext i
  cases i
  · simp [seidelTorusShear_apply_false, loopCocharacter]
  · simp only [MonoidHom.comp_apply, seidelTorusShear_apply_true, loopCocharacter,
      MonoidHom.pi_apply, Bool.false_eq_true, ite_true, ite_false, seidelFibreCharacter_apply,
      zpowGroupHom_apply]
    rw [show (t ^ b) ^ (-k) = t ^ (b * (-k)) from (zpow_mul t b (-k)).symm, ← zpow_add]
    congr 1
    ring

lemma torusBorelPullback_castTarget
    {F : Type} [TopologicalSpace F]
    {B : MulAction (Bool → ℂˣ) F}
    (cB : @ContinuousSMul (Bool → ℂˣ) F B.toSMul _ _)
    {U U' : MulAction (Unit → ℂˣ) F}
    (cU : @ContinuousSMul (Unit → ℂˣ) F U.toSMul _ _)
    (cU' : @ContinuousSMul (Unit → ℂˣ) F U'.toSMul _ _)
    (hU : U = U')
    (φ φ' : (Unit → ℂˣ) →* (Bool → ℂˣ)) (hφ : Continuous φ) (hφ' : Continuous φ')
    (hφφ' : φ = φ')
    (hf : ∀ (t : Unit → ℂˣ) (y : F),
      (@SMul.smul (Unit → ℂˣ) F U.toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F B.toSMul) (φ t) y)
    (hf' : ∀ (t : Unit → ℂˣ) (y : F),
      (@SMul.smul (Unit → ℂˣ) F U'.toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F B.toSMul) (φ' t) y)
    (x : ↥(@torusBorelCohomology Bool F _ B)) :
    castTorusBorel hU
      (@torusBorelPullback Unit Bool F F _ U _ B _ _ cU cB φ hφ (ContinuousMap.id F) hf x) =
    @torusBorelPullback Unit Bool F F _ U' _ B _ _ cU' cB φ' hφ'
      (ContinuousMap.id F) hf' x := by
  subst hU
  subst hφφ'
  rw [castTorusBorel_refl]

lemma unitTorusBorelComparison_castBorel
    {F : Type} [TopologicalSpace F]
    {A A' : MulAction ℂˣ F} (hA : A = A')
    (cA : @ContinuousSMul ℂˣ F A.toSMul _ _)
    (cA' : @ContinuousSMul ℂˣ F A'.toSMul _ _)
    (x : @BorelCohomologyRing F _ A cA ℂ _) :
    castTorusBorel (congrArg (fun act : MulAction ℂˣ F => @unitTorusAction F act) hA)
      ((@unitTorusBorelComparison_existsUnique F _ A cA).choose x) =
    (@unitTorusBorelComparison_existsUnique F _ A' cA').choose
      (castBorel hA cA cA' x) := by
  cases hA
  rw [castTorusBorel_refl, castBorel_refl]

lemma seidelTransport_restriction_eq (k a b : ℤ)
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T1).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (z : SeidelFibreCohomology 0 (ComplexPoint Y.over)) :
    @torusBorelOneParameterRestriction a b (ComplexPoint Y.over) _
        (seidelFibreAction k (ComplexPoint Y.over))
        (seidelFibreAction_continuousSMul k (ComplexPoint Y.over))
        (seidelTransport k (ComplexPoint Y.over) z) =
    castBorel
      (show @loopCocharacterAction (a - k * b) b (ComplexPoint Y.over) _
              (seidelFibreAction 0 (ComplexPoint Y.over)) =
            @loopCocharacterAction a b (ComplexPoint Y.over) _
              (seidelFibreAction k (ComplexPoint Y.over)) from
        (seidelFibre_loopAction_eq k a b (ComplexPoint Y.over)).symm)
      (@loopCocharacterAction_continuousSMul (a - k * b) b (ComplexPoint Y.over) _
        (seidelFibreAction 0 (ComplexPoint Y.over))
        (seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)))
      (@loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over) _
        (seidelFibreAction k (ComplexPoint Y.over))
        (seidelFibreAction_continuousSMul k (ComplexPoint Y.over)))
      (@torusBorelOneParameterRestriction (a - k * b) b (ComplexPoint Y.over) _
        (seidelFibreAction 0 (ComplexPoint Y.over))
        (seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)) z) := by
  classical
  let F := ComplexPoint Y.over
  change @torusBorelOneParameterRestriction a b F _
        (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
        (seidelTransport k F z) =
    castBorel
      (show @loopCocharacterAction (a - k * b) b F _
              (seidelFibreAction 0 F) =
            @loopCocharacterAction a b F _
              (seidelFibreAction k F) from
        (seidelFibre_loopAction_eq k a b F).symm)
      (@loopCocharacterAction_continuousSMul (a - k * b) b F _
        (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F))
      (@loopCocharacterAction_continuousSMul a b F _
        (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F))
      (@torusBorelOneParameterRestriction (a - k * b) b F _
        (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F) z)
  let φl : (Unit → ℂˣ) →* (Bool → ℂˣ) :=
    (loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
  let φ0 : (Unit → ℂˣ) →* (Bool → ℂˣ) :=
    (loopCocharacter (a - k * b) b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
  let φs : (Bool → ℂˣ) →* (Bool → ℂˣ) := seidelTorusShear k
  have hφeq : φs.comp φl = φ0 := by
    dsimp only [φs, φl, φ0]
    rw [← MonoidHom.comp_assoc, loopCocharacter_shear_comp]
  have hφl : Continuous φl :=
    (loopCocharacter_continuous a b).comp (continuous_apply ())
  have hφ0 : Continuous φ0 :=
    (loopCocharacter_continuous (a - k * b) b).comp (continuous_apply ())
  have hφs : Continuous φs := seidelTorusShear_continuous k
  have hfl : ∀ (t : Unit → ℂˣ) (y : F),
      (@SMul.smul (Unit → ℂˣ) F (seidelLoopUnitAction k a b F).toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction k F).toSMul) (φl t) y := by
    intro t y
    rfl
  have hf0 : ∀ (t : Unit → ℂˣ) (y : F),
      (@SMul.smul (Unit → ℂˣ) F (seidelLoopUnitAction 0 (a - k * b) b F).toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction 0 F).toSMul) (φ0 t) y := by
    intro t y
    rfl
  have hfs : ∀ (t : Bool → ℂˣ) (y : F),
      (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction k F).toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction 0 F).toSMul) (φs t) y := by
    intro t y
    rw [show (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction k F).toSMul) t y =
        seidelFibreCharacter k t • y from rfl]
    rw [show (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction 0 F).toSMul) (φs t) y =
        seidelFibreCharacter 0 (φs t) • y from rfl]
    rw [seidelFibreCharacter_zero_shear]
  have hT : seidelTransport k F z =
      @torusBorelPullback Bool Bool F F _
        (seidelFibreAction k F) _ (seidelFibreAction 0 F) _ _
        (seidelFibreAction_continuousSMul k F) (seidelFibreAction_continuousSMul 0 F)
        φs hφs (ContinuousMap.id F) hfs z := by
    have h1 : seidelTransport k F z = seidelTransportHom k F z := by
      simpa using congrArg
        (fun f : SeidelFibreCohomology 0 F →ₐ[ℂ] SeidelFibreCohomology k F => f z)
        (seidelTransport_toAlgHom k F)
    rw [h1]
    exact congrArg
      (fun f : SeidelFibreCohomology 0 F →ₐ[ℂ] SeidelFibreCohomology k F => f z)
      (seidelTransportHom_def k F)
  have hL := @torusBorelOneParameterRestriction_apply a b F _
      (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
      (seidelTransport k F z)
  rw [hT] at hL
  have hR := @torusBorelOneParameterRestriction_apply (a - k * b) b F _
      (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F) z
  have hAeq : seidelLoopAction 0 (a - k * b) b F =
      seidelLoopAction k a b F :=
    (seidelFibre_loopAction_eq k a b F).symm
  have hUeq : seidelLoopUnitAction 0 (a - k * b) b F =
      seidelLoopUnitAction k a b F :=
    congrArg (fun act : MulAction ℂˣ F => @unitTorusAction F act) hAeq
  have hfK : ∀ (t : Unit → ℂˣ) (y : F),
      (@SMul.smul (Unit → ℂˣ) F (seidelLoopUnitAction k a b F).toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction 0 F).toSMul)
          ((φs.comp φl) t) y := by
    intro t y
    rw [show (@SMul.smul (Unit → ℂˣ) F (seidelLoopUnitAction k a b F).toSMul) t y =
        (@SMul.smul (Bool → ℂˣ) F (seidelFibreAction k F).toSMul) (φl t) y from hfl t y]
    exact hfs (φl t) y
  have hcomp := @torusBorelPullback_comp Unit Bool Bool F F F
    _ _ _ _ (seidelLoopUnitAction k a b F) (seidelLoopUnitCont k a b F)
    _ (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
    _ (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F)
    φl hφl φs hφs (ContinuousMap.id F) hfl (ContinuousMap.id F) hfs hfK
  have hcompz :
      @torusBorelPullback Unit Bool F F _ (seidelLoopUnitAction k a b F) _
          (seidelFibreAction 0 F) _ _
          (seidelLoopUnitCont k a b F) (seidelFibreAction_continuousSMul 0 F)
          (φs.comp φl) (hφs.comp hφl) (ContinuousMap.id F) hfK z =
      @torusBorelPullback Unit Bool F F _ (seidelLoopUnitAction k a b F) _
          (seidelFibreAction k F) _ _
          (seidelLoopUnitCont k a b F) (seidelFibreAction_continuousSMul k F)
          φl hφl (ContinuousMap.id F) hfl
          (@torusBorelPullback Bool Bool F F _ (seidelFibreAction k F) _
            (seidelFibreAction 0 F) _ _
            (seidelFibreAction_continuousSMul k F) (seidelFibreAction_continuousSMul 0 F)
            φs hφs (ContinuousMap.id F) hfs z) := by
    simpa only [AlgHom.comp_apply, ContinuousMap.id_comp] using congrArg
      (fun f : ↥(@torusBorelCohomology Bool F _ (seidelFibreAction 0 F)) →ₐ[ℂ]
          ↥(@torusBorelCohomology Unit F _ (seidelLoopUnitAction k a b F)) => f z) hcomp
  let uAk : @BorelCohomologyRing F _ (seidelLoopAction k a b F) (seidelLoopCont k a b F) ℂ _ ≃ₐ[ℂ]
      ↥(@torusBorelCohomology Unit F _ (seidelLoopUnitAction k a b F)) :=
    (@unitTorusBorelComparison_existsUnique F _ (seidelLoopAction k a b F)
      (seidelLoopCont k a b F)).choose
  let uA0 : @BorelCohomologyRing F _ (seidelLoopAction 0 (a - k * b) b F)
        (seidelLoopCont 0 (a - k * b) b F) ℂ _ ≃ₐ[ℂ]
      ↥(@torusBorelCohomology Unit F _ (seidelLoopUnitAction 0 (a - k * b) b F)) :=
    (@unitTorusBorelComparison_existsUnique F _ (seidelLoopAction 0 (a - k * b) b F)
      (seidelLoopCont 0 (a - k * b) b F)).choose
  apply uAk.injective
  rw [hT]
  rw [hL, hR]
  dsimp only [uAk, uA0]
  simp only [AlgEquiv.coe_toAlgHom]
  rw [AlgEquiv.apply_symm_apply]
  rw [← unitTorusBorelComparison_castBorel (F := F) hAeq
    (seidelLoopCont 0 (a - k * b) b F) (seidelLoopCont k a b F)
    (uA0.symm (@torusBorelPullback Unit Bool F F _ (seidelLoopUnitAction 0 (a - k * b) b F) _
      (seidelFibreAction 0 F) _ _ (seidelLoopUnitCont 0 (a - k * b) b F)
      (seidelFibreAction_continuousSMul 0 F) φ0 hφ0 (ContinuousMap.id F) hf0 z))]
  rw [AlgEquiv.apply_symm_apply]
  rw [torusBorelPullback_castTarget (B := seidelFibreAction 0 F)
    (seidelFibreAction_continuousSMul 0 F)
    (U := seidelLoopUnitAction 0 (a - k * b) b F)
    (U' := seidelLoopUnitAction k a b F)
    (seidelLoopUnitCont 0 (a - k * b) b F) (seidelLoopUnitCont k a b F)
    hUeq φ0 (φs.comp φl) hφ0 (hφs.comp hφl) hφeq.symm hf0 hfK
    z]
  exact hcompz.symm

lemma isGeometricBorelDescendantValue_cast
    {Y : SmoothProjectiveComplexVariety}
    {m1 m2 : ModObj (T1).X Y.over}
    {a1 a2 : MulAction ℂˣ (ComplexPoint Y.over)}
    {c1 : @ContinuousSMul ℂˣ (ComplexPoint Y.over) a1.toSMul _ _}
    {c2 : @ContinuousSMul ℂˣ (ComplexPoint Y.over) a2.toSMul _ _}
    (hm : m1 = m2) (ha : a1 = a2)
    {n : ℕ} {d : effectiveNumericalCurveClasses Y.structureMap}
    {ins1 : Fin n → @BorelCohomologyRing (ComplexPoint Y.over) _ a1 c1 ℂ _}
    {ins2 : Fin n → @BorelCohomologyRing (ComplexPoint Y.over) _ a2 c2 ℂ _}
    (hins : ∀ i, castBorel ha c1 c2 (ins1 i) = ins2 i)
    {a : Fin n → ℕ} {p : Polynomial ℂ}
    (h : @IsGeometricBorelDescendantValue Y m1 a1 c1 n d ins1 a p) :
    @IsGeometricBorelDescendantValue Y m2 a2 c2 n d ins2 a p := by
  subst hm
  subst ha
  have hc : c2 = c1 := Subsingleton.elim c2 c1
  subst hc
  change ∀ i, castBorel rfl c2 c2 (ins1 i) = ins2 i at hins
  have hins_eq : ins1 = ins2 := by
    funext i
    have hi := hins i
    rw [castBorel_refl] at hi
    exact hi
  rw [hins_eq] at h
  exact h

lemma seidelFibrePairing_transport (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T1).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (x y : SeidelFibreCohomology 0 (ComplexPoint Y.over)) :
    seidelFibrePairing k Y action (seidelTransport k (ComplexPoint Y.over) x)
        (seidelTransport k (ComplexPoint Y.over) y) =
      seidelParameterShift k (seidelFibrePairing 0 Y action x y) := by
  classical
  let F := ComplexPoint Y.over
  change seidelFibrePairing k Y action (seidelTransport k F x) (seidelTransport k F y) =
    seidelParameterShift k (seidelFibrePairing 0 Y action x y)
  let q : MvPolynomial Bool ℂ := seidelFibrePairing 0 Y action x y
  let p : MvPolynomial Bool ℂ := seidelParameterShift k q
  have hp : @IsTorusGromovWittenValue Y (seidelFibreModObj k Y) (seidelFibreAction k F)
      (seidelFibreAction_continuousSMul k F) 3 0
      ![seidelTransport k F x, seidelTransport k F y, (1 : SeidelFibreCohomology k F)] p := by
    rw [isTorusGromovWittenValue_iff]
    intro a b
    have hval0 := seidelFibrePairing_isTorusGromovWittenValue 0 Y action x y
    have h0 := (@isTorusGromovWittenValue_iff Y (seidelFibreModObj 0 Y)
        (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F)
        3 0 ![x, y, 1] q).mp hval0 (a - k * b) b
    rw [← seidelParameterShift_aeval k a b q] at h0
    let ins0 : Fin 3 → @BorelCohomologyRing F _ (seidelLoopAction 0 (a - k * b) b F)
        (seidelLoopCont 0 (a - k * b) b F) ℂ _ :=
      fun i => @torusBorelOneParameterRestriction (a - k * b) b F _
        (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F) (![x, y, 1] i)
    let insK : Fin 3 → @BorelCohomologyRing F _ (seidelLoopAction k a b F)
        (seidelLoopCont k a b F) ℂ _ :=
      fun i => @torusBorelOneParameterRestriction a b F _
        (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
        (![seidelTransport k F x, seidelTransport k F y,
            (1 : SeidelFibreCohomology k F)] i)
    have haeq : seidelLoopAction 0 (a - k * b) b F = seidelLoopAction k a b F :=
      (seidelFibre_loopAction_eq k a b F).symm
    have hmod_eq : (letI := seidelFibreModObj 0 Y;
        Mod.scalarRestriction (loopTorusCocharacter (a - k * b) b).hom.hom Y.over) =
      (letI := seidelFibreModObj k Y;
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over) :=
      (seidelModObj_loopRestriction_eq k a b Y).symm
    have hins : ∀ i, castBorel haeq (seidelLoopCont 0 (a - k * b) b F)
        (seidelLoopCont k a b F) (ins0 i) = insK i := by
      intro i
      fin_cases i
      · exact (seidelTransport_restriction_eq k a b Y x).symm
      · exact (seidelTransport_restriction_eq k a b Y y).symm
      · change castBorel haeq (seidelLoopCont 0 (a - k * b) b F) (seidelLoopCont k a b F)
            (@torusBorelOneParameterRestriction (a - k * b) b F _
              (seidelFibreAction 0 F) (seidelFibreAction_continuousSMul 0 F)
              (1 : SeidelFibreCohomology 0 F)) =
          @torusBorelOneParameterRestriction a b F _
            (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F)
            (1 : SeidelFibreCohomology k F)
        rw [map_one, map_one, castBorel_one haeq (seidelLoopCont 0 (a - k * b) b F)
          (seidelLoopCont k a b F)]
    exact isGeometricBorelDescendantValue_cast hmod_eq haeq hins h0
  have hloop := seidelFibre_isLoopTorusAction_public k Y action
  have hpair := seidelFibrePairing_isTorusGromovWittenValue k Y action
    (seidelTransport k F x) (seidelTransport k F y)
  have huniq := @torusGromovWitten_existsUnique Y (seidelFibreModObj k Y)
    (seidelFibreAction k F) (seidelFibreAction_continuousSMul k F) hloop 3 0
    ![seidelTransport k F x, seidelTransport k F y, (1 : SeidelFibreCohomology k F)]
  exact huniq.unique hpair hp

end HodgeAtoms

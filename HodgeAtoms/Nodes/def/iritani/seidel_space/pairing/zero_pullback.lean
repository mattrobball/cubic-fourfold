module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.one_parameter_pullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfection
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_loop_restriction_instances
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_pairing_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
public import TauCeti.Algebra.MvPolynomial.Polynomial
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Group.Int.TypeTags

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The fibre pairing in degree zero of classes pulled back from rank-one Borel cohomology is
the rank-one equivariant pairing evaluated at the weight-one parameter `λ`. -/
theorem seidelFibrePairing_zero_pullback (Y : SmoothProjectiveComplexVariety)
    [hbase : ModObj (T).X Y.over]
    [hMul : MulAction ℂˣ (ComplexPoint Y.over)]
    [hCont : ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (u v : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
    seidelFibrePairing 0 Y action (seidelFibrePullback 0 (ComplexPoint Y.over) u)
        (seidelFibrePullback 0 (ComplexPoint Y.over) v) =
      Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
        ((geometricBorelFundamentalSolutionRealization Y action).2.choose u v) := by
  classical
  let A0 : MulAction (Bool → ℂˣ) (ComplexPoint Y.over) :=
    @seidelFibreAction 0 (ComplexPoint Y.over) hMul
  let c0 : ContinuousSMul (Bool → ℂˣ) (ComplexPoint Y.over) :=
    @seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over) _ hMul hCont
  letI : MulAction (Bool → ℂˣ) (ComplexPoint Y.over) := A0
  letI : ContinuousSMul (Bool → ℂˣ) (ComplexPoint Y.over) := c0
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)).X Y.over := seidelFibreModObj 0 Y
  let pairing := (geometricBorelFundamentalSolutionRealization Y action).2.choose
  let q : Polynomial ℂ := pairing u v
  let P : MvPolynomial Bool ℂ :=
    seidelFibrePairing 0 Y action (seidelFibrePullback 0 (ComplexPoint Y.over) u) (seidelFibrePullback 0 (ComplexPoint Y.over) v)
  change P = Polynomial.aeval (R := ℂ) (MvPolynomial.X true) q
  have hmod (b : ℤ) :
      (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _ (loopTorusCocharacter 1 b).hom.hom _ Y.over
        (seidelFibreModObj 0 Y)) = hbase := by
    let e0 : ULift (Fin 1) →₀ ℤ := Finsupp.single (⟨0⟩ : ULift (Fin 1)) 1
    let psi_b : Multiplicative (ULift Bool →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative
        (((1 : ℤ) • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))
    let m0 : ULift Bool →₀ ℤ :=
      Finsupp.single (⟨true⟩ : ULift Bool) (1 : ℤ) + Finsupp.single (⟨false⟩ : ULift Bool) (0 : ℤ)
    let eval0 : Multiplicative (ULift (Fin 1) →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1)))
    have hpow : TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) 1 =
        𝟙 (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ) := by
      rw [TauCeti.DiagonalizableGroup.powEndGroupSchemeMap_def]
      rw [TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def]
      rw [← TauCeti.DiagonalizableGroup.groupSchemeMap_id ℂ TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup]
      rw [TauCeti.DiagonalizableGroup.groupSchemeMap_inj ℂ]
      apply TauCeti.FGCommGrpCat.hom_ext
      apply MonoidHom.ext
      intro x
      simp only [TauCeti.FGCommGrpCat.hom_hom_ofHom, TauCeti.FGCommGrpCat.hom_hom_id]
      change (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv (ULift (Multiplicative ℤ))
          (ULift.up (Multiplicative.ofAdd 1))) x = x
      rcases x with ⟨n⟩
      rw [TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]
      apply ULift.down_injective
      rw [ULift.pow_down]
      change (Multiplicative.ofAdd 1 : Multiplicative ℤ) ^ (Multiplicative.toAdd n) = n
      rw [show Multiplicative.ofAdd 1 = Multiplicative.ofAdd (1 : ℤ) from rfl,
        ← Int.ofAdd_mul (1 : ℤ) (Multiplicative.toAdd n)]
      simp
    have hmid : TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool) psi_b ≫
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 =
        TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) 1 := by
      rw [TauCeti.SplitTorus.cocharacterGroupSchemeMap_comp_characterGroupSchemeMap]
      congr 1
      change TauCeti.SplitTorus.latticePairing
        (Finsupp.single (⟨true⟩ : ULift Bool) (1 : ℤ) + Finsupp.single (⟨false⟩ : ULift Bool) (0 : ℤ))
        (Additive.ofMul (AddMonoidHom.toMultiplicative
          (((1 : ℤ) • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
            b • Finsupp.applyAddHom (⟨false⟩ : ULift Bool))))) = 1
      rw [HodgeAtoms.latticePairing_bool]
      simp
    let G := TauCeti.SplitTorus.characterGroup (ULift (Fin 1))
    let f_ch : TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup ⟶ G :=
      TauCeti.FGCommGrpCat.ofHom
        (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv (Multiplicative (ULift (Fin 1) →₀ ℤ))
          (Multiplicative.ofAdd e0))
    let f_co : G ⟶ TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup :=
      TauCeti.FGCommGrpCat.ofHom
        ((MulEquiv.ulift.symm : Multiplicative ℤ ≃*
          ULift (Multiplicative ℤ)).toMonoidHom.comp eval0)
    have hch_def : TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 =
        TauCeti.DiagonalizableGroup.groupSchemeMap ℂ f_ch := by
      exact (TauCeti.SplitTorus.characterGroupSchemeMap_def (R := ℂ) (sigma := ULift (Fin 1)) e0).trans
        (TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def (R := ℂ) G (Multiplicative.ofAdd e0))
    have hco_def : TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0 =
        TauCeti.DiagonalizableGroup.groupSchemeMap ℂ f_co := by
      exact (TauCeti.SplitTorus.cocharacterGroupSchemeMap_def (R := ℂ) (sigma := ULift (Fin 1)) eval0).trans
        (TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap_def (R := ℂ) G eval0)
    have hlat : f_co ≫ f_ch = 𝟙 G := by
      apply TauCeti.FGCommGrpCat.hom_ext
      rw [TauCeti.FGCommGrpCat.hom_hom_comp, TauCeti.FGCommGrpCat.hom_hom_id]
      apply MonoidHom.ext
      intro m
      change (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv
          (Multiplicative (ULift (Fin 1) →₀ ℤ))
          (Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift (Fin 1)) 1)))
        (ULift.up (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1)))
            (show Multiplicative (ULift (Fin 1) →₀ ℤ) from m))) =
          (show Multiplicative (ULift (Fin 1) →₀ ℤ) from m)
      rw [TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]
      apply Multiplicative.ext
      rw [toAdd_zpow, toAdd_ofAdd]
      simp only [AddMonoidHom.toMultiplicative_apply_apply, Finsupp.applyAddHom_apply]
      apply Finsupp.ext
      intro i
      rw [Finsupp.smul_apply, Finsupp.single_apply]
      rcases i with ⟨i⟩
      fin_cases i
      simp
    have hchco : TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0 = 𝟙 T := by
      calc
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap ℂ f_ch ≫
            TauCeti.DiagonalizableGroup.groupSchemeMap ℂ f_co :=
          congrArg₂ (fun f g => f ≫ g) hch_def hco_def
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap ℂ (f_co ≫ f_ch) :=
          (TauCeti.DiagonalizableGroup.groupSchemeMap_comp (R := ℂ) f_co f_ch).symm
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap ℂ (𝟙 G) := by rw [hlat]
        _ = 𝟙 (TauCeti.DiagonalizableGroup.groupScheme ℂ G) :=
          TauCeti.DiagonalizableGroup.groupSchemeMap_id ℂ G
        _ = 𝟙 T := rfl
    have hpsi : loopTorusCocharacter 1 b ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0) = 𝟙 T := by
      calc
        _ = (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 ≫
              TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool) psi_b) ≫
              (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
                TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0) := by
            rw [loopTorusCocharacter_eq]
        _ = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 ≫
              (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool) psi_b ≫
                TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0) ≫
              TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0 := by
            simp only [Category.assoc]
        _ = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 ≫
              TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) 1 ≫
              TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0 := by
            rw [hmid]
        _ = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) e0 ≫
              TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0 := by
            rw [hpow]; simp
        _ = 𝟙 T := hchco
    have hseidelEq : seidelFibreModObj 0 Y =
        @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
          (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
            TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0).hom.hom
          _ Y.over hbase := rfl
    have hcomp := mod_scalarRestriction_comp
      (f := (loopTorusCocharacter 1 b).hom.hom)
      (g := (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0).hom.hom)
      Y.over
    have hLHS : @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _ (loopTorusCocharacter 1 b).hom.hom _ Y.over
        (seidelFibreModObj 0 Y) =
        @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
          (loopTorusCocharacter 1 b ≫
            (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
              TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0)).hom.hom
          _ Y.over hbase := by
      rw [hseidelEq]; exact hcomp
    rw [hLHS]
    have hpsiOver' : (loopTorusCocharacter 1 b ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0)).hom.hom =
        𝟙 (T).X := by
      rw [show loopTorusCocharacter 1 b ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0) = 𝟙 T from hpsi]
      exact CategoryTheory.Grp.id_hom_hom T
    apply ModObj.ext
    change MonoidalLeftActionStruct.actionHomLeft
      (loopTorusCocharacter 1 b ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m0 ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1)) eval0)).hom.hom
      Y.over ≫ hbase.smul = hbase.smul
    rw [hpsiOver']
    simp
  have hact (b : ℤ) :
      (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ (@seidelFibreAction 0 (ComplexPoint Y.over) hMul) : MulAction ℂˣ (ComplexPoint Y.over)) = hMul := by
    apply MulAction.ext
    funext t x
    change @SMul.smul ℂˣ (ComplexPoint Y.over) hMul.toSMul (seidelFibreCharacter 0 (loopCocharacter 1 b t)) x =
      @SMul.smul ℂˣ (ComplexPoint Y.over) hMul.toSMul t x
    have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter 1 b) t
    simp only [MonoidHom.comp_apply, zpowGroupHom_apply, zpow_one] at h
    rw [h]
  have hPval : IsTorusGromovWittenValue Y 3 0
      ![seidelFibrePullback 0 (ComplexPoint Y.over) u, seidelFibrePullback 0 (ComplexPoint Y.over) v,
        (1 : SeidelFibreCohomology 0 (ComplexPoint Y.over))] P :=
    seidelFibrePairing_isTorusGromovWittenValue 0 Y action
      (seidelFibrePullback 0 (ComplexPoint Y.over) u) (seidelFibrePullback 0 (ComplexPoint Y.over) v)
  let insOrig : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ := ![u, v, 1]
  let hspec := (geometricBorelFundamentalSolutionRealization Y action).2.choose_spec
  have hqval : @IsGeometricBorelDescendantValue Y hbase hMul hCont 3 0 insOrig (fun _ => 0)
      (pairing u v) := by
    have hinput := hspec.choose_spec
    exact hinput.1 u v
  have hfeq : ∀ b : ℤ,
      MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) P = q := by
    intro b
    let vLoop : Fin 3 → @torusBorelCohomology Bool (ComplexPoint Y.over) _ A0 :=
      ![(@seidelFibrePullback 0 (ComplexPoint Y.over) _ hMul hCont u),
        (@seidelFibrePullback 0 (ComplexPoint Y.over) _ hMul hCont v),
        (1 : @torusBorelCohomology Bool (ComplexPoint Y.over) _ A0)]
    have hPloop : @IsGeometricBorelDescendantValue Y
        (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _ (loopTorusCocharacter 1 b).hom.hom _ Y.over
          (seidelFibreModObj 0 Y))
        (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ A0)
        (@loopCocharacterAction_continuousSMul 1 b (ComplexPoint Y.over) _ A0 c0) 3 0
        (fun i => @torusBorelOneParameterRestriction 1 b (ComplexPoint Y.over) _ A0 c0 (vLoop i)) (fun _ => 0)
        (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) P) :=
      (isTorusGromovWittenValue_iff Y 3 0 vLoop P).mp hPval 1 b
    let insLoop : Fin 3 → @BorelCohomologyRing (ComplexPoint Y.over) _ (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ A0)
        (@loopCocharacterAction_continuousSMul 1 b (ComplexPoint Y.over) _ A0 c0) ℂ _ :=
      fun i => @torusBorelOneParameterRestriction 1 b (ComplexPoint Y.over) _ A0 c0 (vLoop i)
    have hins : ∀ i, @castBorel (ComplexPoint Y.over) _ (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ A0) hMul (hact b)
        (@loopCocharacterAction_continuousSMul 1 b (ComplexPoint Y.over) _ A0 c0) hCont (insLoop i) = insOrig i := by
      intro i
      fin_cases i
      · simp only [insLoop, vLoop, insOrig]
        exact torusBorelOneParameterRestriction_one_comp_seidelFibrePullback Y b u
      · simp only [insLoop, vLoop, insOrig]
        exact torusBorelOneParameterRestriction_one_comp_seidelFibrePullback Y b v
      · simp only [insLoop, vLoop, insOrig]
        change @castBorel (ComplexPoint Y.over) _ (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ A0) hMul (hact b)
          (@loopCocharacterAction_continuousSMul 1 b (ComplexPoint Y.over) _ A0 c0) hCont
          (@torusBorelOneParameterRestriction 1 b (ComplexPoint Y.over) _ A0 c0
            (1 : @torusBorelCohomology Bool (ComplexPoint Y.over) _ A0)) = 1
        rw [map_one]
        exact castBorel_one _ _ _
    have hPgeo_orig : @IsGeometricBorelDescendantValue Y hbase hMul hCont 3 0 insOrig (fun _ => 0)
        (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) P) :=
      @isGeometricBorelDescendantValue_cast Y
        (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _ (loopTorusCocharacter 1 b).hom.hom _
          Y.over (seidelFibreModObj 0 Y))
        hbase
        (@loopCocharacterAction 1 b (ComplexPoint Y.over) _ A0) hMul
        (@loopCocharacterAction_continuousSMul 1 b (ComplexPoint Y.over) _ A0 c0) hCont
        (hmod b) (hact b) 3 0
        (fun i => @torusBorelOneParameterRestriction 1 b (ComplexPoint Y.over) _ A0 c0 (vLoop i)) insOrig hins
        (fun _ => 0) _ hPloop
    exact geometricBorelDescendantValue_unique Y (borelLambda_aeval_punit_injective) 3 0 insOrig
      (fun _ => 0) _ _ hPgeo_orig hqval
  let R : MvPolynomial Bool ℂ := P - Polynomial.aeval (R := ℂ) (MvPolynomial.X true) q
  have hR0 : R = 0 := by
    have hline : ∀ (b : ℤ) (c : ℂ),
        MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c) R = 0 := by
      intro b c
      have hb := congrArg (fun p : Polynomial ℂ => Polynomial.eval c p) (hfeq b)
      have hL : (MvPolynomial.aeval (fun i : Bool =>
          Polynomial.C ((0 : ℂ)) + Polynomial.C (if i then (1 : ℂ) else (b : ℂ)) * Polynomial.X) P).eval c =
          MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c) P := by
        have h := MvPolynomial.eval_aeval_C_add_C_mul_X P
          (fun _ : Bool => (0 : ℂ)) (fun i : Bool => if i then (1 : ℂ) else (b : ℂ)) c
        have hfun : (fun _ : Bool => (0 : ℂ)) +
            c • (fun i : Bool => if i then (1 : ℂ) else (b : ℂ)) =
            fun i : Bool => if i then c else (b : ℂ) * c := by
          funext i; cases i <;> simp [mul_comm]
        simpa [hfun] using h
      have hQ : (Polynomial.eval c q) =
          MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c)
            (Polynomial.aeval (MvPolynomial.X true) q) := by
        have h := MvPolynomial.eval_polynomial_aeval (K := ℂ)
          (fun i : Bool => if i then c else (b : ℂ) * c) (MvPolynomial.X true) q
        simpa using h.symm
      have hmap : MvPolynomial.aeval (fun i : Bool =>
          Polynomial.C ((0 : ℂ)) + Polynomial.C (if i then (1 : ℂ) else (b : ℂ)) * Polynomial.X) P =
          MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) P := by
        have hfun : (fun i : Bool => Polynomial.C ((0 : ℂ)) +
            Polynomial.C (if i then (1 : ℂ) else (b : ℂ)) * Polynomial.X) =
            (fun i : Bool => if i then Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X
              else Polynomial.C (b : ℂ) * Polynomial.X) := by
          funext i; cases i <;> simp
        rw [hfun]
      have heq : MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c) P =
          MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c)
            (Polynomial.aeval (MvPolynomial.X true) q) := by
        rw [← hL, hmap]
        exact hb.trans hQ
      have hsub : MvPolynomial.eval (fun i : Bool => if i then c else (b : ℂ) * c)
          (P - Polynomial.aeval (MvPolynomial.X true) q) = 0 := by
        rw [map_sub, heq, sub_self]
      exact hsub
    apply MvPolynomial.funext_set
      (s := fun i : Bool => if i then {z : ℂ | z ≠ 0} else Set.univ)
    · intro i
      cases i
      · exact Set.infinite_univ
      · have hinj : Function.Injective (fun n : ℕ => (n : ℂ) + 1) := by
          intro a b hab
          have h' : (a : ℂ) = (b : ℂ) := add_right_cancel hab
          exact_mod_cast h'
        have hsub : Set.range (fun n : ℕ => (n : ℂ) + 1) ⊆ {z : ℂ | z ≠ 0} := by
          rintro z ⟨n, rfl⟩
          have h : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero n
          simpa using h
        exact (Set.infinite_range_of_injective hinj).mono hsub
    · intro x hx
      have hx0 : x true ≠ 0 := by
        have := hx true (Set.mem_univ true)
        simpa using this
      let z : Bool → ℂ := fun i => if i then x true else 0
      let y : Bool → ℂ := fun i => if i then 0 else 1
      let N := R.totalDegree
      let Tset : Finset ℂ := (Finset.range (N + 1)).image (fun n : ℕ => (n : ℂ) * x true)
      have hcard : R.totalDegree < Tset.card := by
        rw [Finset.card_image_of_injOn]
        · simp [N]
        · intro a ha b hb hab
          have hab' : (a : ℂ) * x true = (b : ℂ) * x true := hab
          have hcast : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ hx0 hab'
          exact_mod_cast hcast
      have hzero : ∀ t ∈ Tset, MvPolynomial.eval (z + t • y) R = 0 := by
        intro t ht
        obtain ⟨n, hnmem, rfl⟩ := Finset.mem_image.mp ht
        have hpoint := hline (n : ℤ) (x true)
        have harg : z + ((n : ℂ) * x true) • y = fun i : Bool =>
            if i then x true else (((n : ℤ) : ℂ) * x true) := by
          funext i
          cases i <;> simp [z, y]
        rw [harg]
        simpa using hpoint
      have hlineall := MvPolynomial.eval_eq_zero_of_eval_eq_zero_on_line R z y Tset hcard hzero
      have hxarg : z + x false • y = x := by
        funext i
        cases i <;> simp [z, y]
      rw [← hxarg]
      simpa using hlineall (x false)
  have hPeq : P = Polynomial.aeval (R := ℂ) (MvPolynomial.X true) q := by
    have := sub_eq_zero.mp hR0
    exact this
  simpa [q, P] using hPeq

end HodgeAtoms

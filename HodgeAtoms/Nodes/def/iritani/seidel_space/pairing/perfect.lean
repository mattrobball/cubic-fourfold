module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes (effectiveNumericalCurveClasses)
open scoped MonObj

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

namespace HodgeAtoms

/-- The algebraic action of the rank-two torus on a Seidel fibre, through the character
`(t, b) ↦ t b^(-k)`, agrees with the analytic action on complex points. -/
private theorem seidelFibre_isLoopTorusAction (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y) :
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    IsLoopTorusAction Y := by
  letI := seidelFibreModObj k Y
  intro h x
  letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let c : Bool → ℂˣ := fun i => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩
  let ψ : (T₂).X ⟶ (T).X :=
    (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
          Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))).hom.hom
  have hscalar : (letI := Mod.scalarRestriction ψ Y.over; h • x) = (h ≫ ψ) • x := by
    change lift h x ≫ (ψ ▷ Y.over ≫ ModObj.smul (M := (T).X) (X := Y.over)) =
      lift (h ≫ ψ) x ≫ ModObj.smul (M := (T).X) (X := Y.over)
    rw [← Category.assoc, lift_whiskerRight]
  have hpoint : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} (Fin 1)) (ClosedPointAction.baseIso.hom ≫ (h ≫ ψ)) ⟨0⟩ =
      seidelFibreCharacter k c := by
    let m : ULift.{0} Bool →₀ ℤ := Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
      Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)
    let χ : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))
    let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T₂).X :=
      ClosedPointAction.baseIso.hom ≫ h
    have hψ : ψ = (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
          χ).hom.hom := rfl
    have hcomp : ClosedPointAction.baseIso.hom ≫ (h ≫ ψ) =
        (p ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m).hom.hom) ≫
          (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
            χ).hom.hom := by
      rw [hψ]; rfl
    rw [hcomp]
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap]
    have hco : TauCeti.SplitTorus.cocharEquiv χ ⟨0⟩ = 1 := by
      have hχ : χ = (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))).toMultiplicative := rfl
      rw [hχ, TauCeti.SplitTorus.cocharEquiv_applyAddHom, Pi.single_eq_same]
    rw [hco, zpow_one]
    rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
    rw [show m = Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
          Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k) from rfl]
    rw [Finsupp.prod_add_index (by intro a _; exact zpow_zero _)
      (by intro a _ b1 b2; exact zpow_add _ b1 b2)]
    rw [Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
    change (c true) ^ (1 : ℤ) * (c false) ^ (-k) = c true * c false ^ (-k)
    rw [zpow_one]
  rw [hscalar]
  change (seidelFibreCharacter k c) • x = (h ≫ ψ) • x
  have hg := action (h ≫ ψ) x
  rw [← hg, hpoint]

/-- The rank-two torus algebraic fibre action at `k` agrees with its analytic action, so it is a
loop torus action. -/
theorem seidelFibre_isLoopTorusAction_public (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y) :
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    IsLoopTorusAction Y :=
  seidelFibre_isLoopTorusAction k Y action

/-- The rank-two equivariant genus-zero primary integral is additive in each insertion slot. -/
theorem torusGromovWitten_add (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ)
    (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) (i : Fin n)
    (x y : torusBorelCohomology Bool (ComplexPoint V.over)) :
    torusGromovWitten V action n δ (Function.update v i (x + y)) =
      torusGromovWitten V action n δ (Function.update v i x) +
      torusGromovWitten V action n δ (Function.update v i y) := by
  have hP : IsTorusGromovWittenValue V n δ (Function.update v i (x + y))
      (torusGromovWitten V action n δ (Function.update v i x) +
        torusGromovWitten V action n δ (Function.update v i y)) := by
    rw [isTorusGromovWittenValue_iff]
    intro a b
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
    letI := loopCocharacterAction a b (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
    let w : Fin n → BorelCohomologyRing (ComplexPoint V.over) ℂ :=
      fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over)
        (Function.update v i x j)
    let w' : Fin n → BorelCohomologyRing (ComplexPoint V.over) ℂ :=
      fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over)
        (Function.update v i y j)
    have hA := (isTorusGromovWittenValue_iff V n δ (Function.update v i x) _).mp
      (isTorusGromovWittenValue_torusGromovWitten V action n δ (Function.update v i x)) a b
    have hB := (isTorusGromovWittenValue_iff V n δ (Function.update v i y) _).mp
      (isTorusGromovWittenValue_torusGromovWitten V action n δ (Function.update v i y)) a b
    have hw : ∀ j, j ≠ i → w' j = w j := by
      intro j hj
      simp only [w, w', Function.update_of_ne hj]
    have hu : Function.update w i (w i + w' i) =
        (fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over)
          (Function.update v i (x + y) j)) := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        simp only [w, w', Function.update_self, map_add]
      · rw [Function.update_of_ne hj]
        simp only [w, Function.update_of_ne hj]
    rw [map_add]
    have hAdd := geometricBorelDescendantValue_add V n δ w w' (fun _ => 0) i _ _ hA hB hw
    rw [hu] at hAdd
    exact hAdd
  exact torusGromovWitten_eq_of_value V action n δ (Function.update v i (x + y)) _ hP

/-- The rank-two equivariant genus-zero primary integral is linear, in each insertion slot, with
respect to multiplication by the equivariant parameters. -/
theorem torusGromovWitten_smul (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ)
    (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) (i : Fin n)
    (f : MvPolynomial Bool ℂ) :
    torusGromovWitten V action n δ
        (Function.update v i ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * v i)) =
      f * torusGromovWitten V action n δ v := by
  have hP : IsTorusGromovWittenValue V n δ
      (Function.update v i ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * v i))
      (f * torusGromovWitten V action n δ v) := by
    rw [isTorusGromovWittenValue_iff]
    intro a b
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
    letI := loopCocharacterAction a b (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint V.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint V.over) ℂ)).toRingHom
    let fspec : Bool → Polynomial ℂ := fun j : Bool =>
      if j then Polynomial.C (a : ℂ) * Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X
    have hA := (isTorusGromovWittenValue_iff V n δ v _).mp
      (isTorusGromovWittenValue_torusGromovWitten V action n δ v) a b
    have h21 := torusBorelOneParameterRestriction_parameterHom a b (ComplexPoint V.over) f
    have hparam : torusBorelOneParameterRestriction a b (ComplexPoint V.over)
          ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * v i) =
        (MvPolynomial.aeval fspec f) •
          torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v i) := by
      rw [map_mul, h21]
      rfl
    have hsm := geometricBorelDescendantValue_smul V n δ
      (fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v j))
      (fun _ => 0) i (MvPolynomial.aeval fspec f)
      (MvPolynomial.aeval fspec (torusGromovWitten V action n δ v)) hA
    have hupd : Function.update
          (fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v j)) i
          ((MvPolynomial.aeval fspec f) •
            torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v i)) =
        (fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over)
          (Function.update v i
            ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * v i) j)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hparam.symm
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [hupd] at hsm
    have hr : MvPolynomial.aeval fspec (f * torusGromovWitten V action n δ v)
        = (MvPolynomial.aeval fspec f) *
          MvPolynomial.aeval fspec (torusGromovWitten V action n δ v) := by
      rw [map_mul]
    rw [hr]
    exact hsm
  exact torusGromovWitten_eq_of_value V action n δ _ _ hP

end HodgeAtoms

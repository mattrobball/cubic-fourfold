module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_action
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_projective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)





/-- The Seidel variety of a smooth projective variety with an algebraic action of the rank-one
torus exists. -/
@[blueprint "seidel_variety_nonempty"]
theorem seidelVariety_nonempty (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    Nonempty (SeidelVariety k Y) := by
  have hA : ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T).X) (X := Y.over) =
        SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y := fun g y => by
    rw [SeidelVarietyHelpers.torusPt_apply]
    exact (_action g y).symm
  let G := SeidelVarietyHelpers.seidelGlued k Y
  let V := SeidelVarietyHelpers.seidelSmoothProjective k Y G
  have hV : V.over = G.gluedOver := SeidelVarietyHelpers.seidelSmoothProjective_over k Y G
  have : IsProjective V.over.hom := V.projective
  have : T2Space (ComplexPoint G.gluedOver) := by
    rw [← hV]
    infer_instance
  obtain ⟨m, hm0, hm1⟩ := SeidelVarietyHelpers.exists_action G hA
  obtain ⟨q, points, hsm, hsj, hq, hp0, hp1⟩ := SeidelVarietyHelpers.exists_quotient G hA
  have hact : letI := m
      letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint G.gluedOver) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (h : 𝟙_ (Over S) ⟶ (T₂).X) (x : SeidelSpace k (ComplexPoint Y.over)),
        points ((fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩) • x) =
          h • points x := by
    intro h x
    refine Quotient.inductionOn x fun p => ?_
    obtain ⟨v, y⟩ := p
    have ht : (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩) =
        fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} Bool) h ⟨i⟩ :=
      funext fun i => (SeidelVarietyHelpers.torusPt_apply _ h ⟨i⟩).symm
    rw [ht]
    set a : ℂˣ := SeidelVarietyHelpers.torusPt (ULift.{0} Bool) h ⟨true⟩ with ha
    set b : ℂˣ := SeidelVarietyHelpers.torusPt (ULift.{0} Bool) h ⟨false⟩ with hb
    change points (seidelMk k (scaleSecondCoordinate b v) (a • y)) =
      lift (C := Over S) h (points (seidelMk k v y)) ≫ m.smul
    by_cases hv : v.val 0 = 0
    · have hv1 : v.val 1 ≠ 0 := fun hv1 => v.property (funext fun i => by
        fin_cases i
        · exact hv
        · exact hv1)
      let s : ℂˣ := Units.mk0 _ hv1
      have hs : (s : ℂ) = v.val 1 := rfl
      have hs' : ((b * s : ℂˣ) : ℂ) = (scaleSecondCoordinate b v).val 1 := by
        rw [Units.val_mul, hs]
        rfl
      rw [hp1 v y s hs, hp1 (scaleSecondCoordinate b v) (a • y) (b * s) hs', hm1, ← ha, ← hb]
      have e1 : (scaleSecondCoordinate b v).val 0 * (((b * s)⁻¹ : ℂˣ) : ℂ) =
          ((b⁻¹ : ℂˣ) : ℂ) * (v.val 0 * ((s⁻¹ : ℂˣ) : ℂ)) := by
        change v.val 0 * (((b * s)⁻¹ : ℂˣ) : ℂ) = _
        rw [mul_inv, Units.val_mul]
        ring
      have e2 : (b * s) ^ (-k) • a • y = (a * b ^ (-k)) • s ^ (-k) • y := by
        rw [smul_smul, smul_smul, mul_zpow]
        congr 1
        rw [mul_comm a, mul_right_comm]
      rw [e1, e2]
    · let s : ℂˣ := Units.mk0 _ hv
      have hs : (s : ℂ) = v.val 0 := rfl
      have hs' : (s : ℂ) = (scaleSecondCoordinate b v).val 0 := rfl
      rw [hp0 v y s hs, hp0 (scaleSecondCoordinate b v) (a • y) s hs', hm0, ← ha, ← hb]
      have e1 : (scaleSecondCoordinate b v).val 1 * ((s⁻¹ : ℂˣ) : ℂ) =
          (b : ℂ) * (v.val 1 * ((s⁻¹ : ℂˣ) : ℂ)) := by
        change (b : ℂ) * v.val 1 * ((s⁻¹ : ℂˣ) : ℂ) = _
        rw [mul_assoc]
      have e2 : s ^ (-k) • a • y = a • s ^ (-k) • y := smul_comm _ _ _
      rw [e1, e2]
  clear hm0 hm1 hp0 hp1
  generalize G.gluedOver = W at m points q hsm hsj hq hact hV
  subst hV
  exact ⟨⟨V, m, points, q, hsm, hsj, hq, hact⟩⟩

end HodgeAtoms

end

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- A Seidel variety of `Y`, chosen once here beside `seidelVariety_nonempty` and sealed as one
definition, so that other files use this def and never choose from the existence theorem
themselves. -/
def seidelVarietyOf (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    SeidelVariety k Y :=
  Classical.choice (seidelVariety_nonempty k Y _action)

section









end

end HodgeAtoms

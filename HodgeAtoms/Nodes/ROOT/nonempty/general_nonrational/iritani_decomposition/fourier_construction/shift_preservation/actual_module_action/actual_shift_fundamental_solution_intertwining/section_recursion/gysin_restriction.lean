module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_loop
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Successive pullbacks are the pullback along the composite. -/
theorem torusBorelPullback_factor {Y Z W : Type} [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
    [ContinuousSMul (Bool → ℂˣ) Y] [TopologicalSpace Z] [MulAction (Bool → ℂˣ) Z]
    [ContinuousSMul (Bool → ℂˣ) Z] [TopologicalSpace W] [MulAction (Bool → ℂˣ) W]
    [ContinuousSMul (Bool → ℂˣ) W] (f : C(Y, Z)) (hf : ∀ (t : Bool → ℂˣ) y, f (t • y) = t • f y)
    (g : C(Z, W)) (hg : ∀ (t : Bool → ℂˣ) z, g (t • z) = t • g z)
    (h : C(Y, W)) (hh : ∀ (t : Bool → ℂˣ) y, h (t • y) = t • h y) (e : ∀ y, g (f y) = h y)
    (x : torusBorelCohomology Bool W) :
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf
        (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id g hg x) =
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id h hh x := by
  obtain rfl : g.comp f = h := ContinuousMap.ext e
  exact (DFunLike.congr_fun (torusBorelPullback_comp (MonoidHom.id (Bool → ℂˣ)) continuous_id
    (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf g hg hh) x).symm

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Every class of the fibre over zero extends to the Seidel space. -/
theorem seidelRestrictZero_surjective : Function.Surjective (seidelRestrictZero k Y) := fun a =>
  let h := (seidelRestrictionPair_existsUnique k Y a 0).choose_spec.1
  ⟨_, h.1⟩

/-- Every class of the fibre over infinity extends to the Seidel space. -/
theorem seidelRestrictInfinity_surjective :
    Function.Surjective (seidelRestrictInfinity k Y) := fun b => by
  obtain ⟨c, hc, -⟩ := seidelRestrictionPair_existsUnique k Y ((seidelTransport k Y).symm b) 0
  refine ⟨c, hc.2.trans ?_⟩
  rw [mul_zero, add_zero, AlgEquiv.apply_symm_apply]

/-- Two classes of the Seidel space vanishing at infinity, with the same restriction at zero
divisible by the loop parameter, are equal. -/
theorem seidel_eq_of_restrictInfinity (c c' : torusBorelCohomology Bool (SeidelSpace k Y))
    (e : SeidelFibreCohomology 0 Y)
    (hc : seidelRestrictZero k Y c = seidelFibreLoopParameter 0 Y * e)
    (hc' : seidelRestrictZero k Y c' = seidelFibreLoopParameter 0 Y * e)
    (h : seidelRestrictInfinity k Y c = 0) (h' : seidelRestrictInfinity k Y c' = 0) : c = c' := by
  have h0 : seidelTransport k Y (seidelFibreLoopParameter 0 Y * e +
      seidelFibreLoopParameter 0 Y * (-e)) = 0 := by
    rw [← mul_add, add_neg_cancel, mul_zero, map_zero]
  exact (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y * e) (-e)).unique
    ⟨hc, h.trans h0.symm⟩ ⟨hc', h'.trans h0.symm⟩

/-- Two classes of the Seidel space vanishing at zero, with the same restriction at infinity
divisible by the loop parameter, are equal. -/
theorem seidel_eq_of_restrictZero (c c' : torusBorelCohomology Bool (SeidelSpace k Y))
    (e : SeidelFibreCohomology k Y)
    (hc : seidelRestrictInfinity k Y c = -(seidelFibreLoopParameter k Y * e))
    (hc' : seidelRestrictInfinity k Y c' = -(seidelFibreLoopParameter k Y * e))
    (h : seidelRestrictZero k Y c = 0) (h' : seidelRestrictZero k Y c' = 0) : c = c' := by
  have h0 : seidelTransport k Y (0 + seidelFibreLoopParameter 0 Y *
      (-((seidelTransport k Y).symm e))) = -(seidelFibreLoopParameter k Y * e) := by
    rw [zero_add, seidelTransport_loopParameter_mul, map_neg, AlgEquiv.apply_symm_apply]
    exact mul_neg (seidelFibreLoopParameter k Y) e
  exact (seidelRestrictionPair_existsUnique k Y 0 (-((seidelTransport k Y).symm e))).unique
    ⟨h, hc.trans h0.symm⟩ ⟨h', hc'.trans h0.symm⟩

/-- The pushforward from the fibre over zero is linear over restriction. -/
theorem seidelGysinZero_restrict (x : torusBorelCohomology Bool (SeidelSpace k Y)) :
    seidelGysinZero k Y (seidelRestrictZero k Y x) = seidelGysinZero k Y 1 * x := by
  refine seidel_eq_of_restrictInfinity k Y _ _ (seidelRestrictZero k Y x)
    (seidelGysinZero_restrictZero k Y _) ?_ (seidelGysinZero_restrictInfinity k Y _) ?_
  · rw [map_mul, seidelGysinZero_restrictZero, mul_one]
  · rw [map_mul, seidelGysinZero_restrictInfinity, zero_mul]

/-- The pushforward from the fibre over infinity is linear over restriction. -/
theorem seidelGysinInfinity_restrict (x : torusBorelCohomology Bool (SeidelSpace k Y)) :
    seidelGysinInfinity k Y (seidelRestrictInfinity k Y x) = seidelGysinInfinity k Y 1 * x := by
  refine seidel_eq_of_restrictZero k Y _ _ (seidelRestrictInfinity k Y x)
    (seidelGysinInfinity_restrictInfinity k Y _) ?_ (seidelGysinInfinity_restrictZero k Y _) ?_
  · rw [map_mul, seidelGysinInfinity_restrictInfinity, mul_one]
    exact neg_mul (seidelFibreLoopParameter k Y) (seidelRestrictInfinity k Y x)
  · rw [map_mul, seidelGysinInfinity_restrictZero, zero_mul]

/-- The pushforward of the unit from the fibre over zero is natural for maps of Seidel spaces
over the projective line. -/
theorem seidelGysinZero_pullback_one {k : ℤ} {Y Z : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (g : C(Y, Z)) (hg : ∀ (t : ℂˣ) y, g (t • y) = t • g y)
    (q : C(SeidelSpace k Y, SeidelSpace k Z)) (hq : ∀ (t : Bool → ℂˣ) x, q (t • x) = t • q x)
    (hmk : ∀ v y, q (seidelMk k v y) = seidelMk k v (g y)) :
    letI := seidelSpaceAction_continuousSMul k Y
    letI := seidelSpaceAction_continuousSMul k Z
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq (seidelGysinZero k Z 1) =
      seidelGysinZero k Y 1 := by
  have := seidelSpaceAction_continuousSMul k Y
  have := seidelSpaceAction_continuousSMul k Z
  have eZero : ∀ x, seidelRestrictZero k Y
      (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq x) =
      (letI := seidelFibreAction 0 Y
       letI := seidelFibreAction_continuousSMul 0 Y
       letI := seidelFibreAction 0 Z
       letI := seidelFibreAction_continuousSMul 0 Z
       torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id g
         (fun t y => hg (seidelFibreCharacter 0 t) y) (seidelRestrictZero k Z x)) := by
    intro x
    let := seidelFibreAction 0 Y
    have := seidelFibreAction_continuousSMul 0 Y
    let := seidelFibreAction 0 Z
    have := seidelFibreAction_continuousSMul 0 Z
    have hc : ∀ y, q (seidelFibreZero k Y y) = seidelFibreZero k Z (g y) := fun y => by
      rw [seidelFibreZero_apply, seidelFibreZero_apply, hmk]
    rw [seidelRestrictZero_eq, seidelRestrictZero_eq]
    exact (torusBorelPullback_factor (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) q hq
      ((seidelFibreZero k Z).comp g)
      (fun t y => (congrArg (seidelFibreZero k Z) (hg _ y)).trans
        (seidelFibreZero_equivariant k Z t (g y))) hc x).trans
      (torusBorelPullback_factor g (fun t y => hg (seidelFibreCharacter 0 t) y)
        (seidelFibreZero k Z) (seidelFibreZero_equivariant k Z) _ _ (fun _ => rfl) x).symm
  have eInfinity : ∀ x, seidelRestrictInfinity k Y
      (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq x) =
      (letI := seidelFibreAction k Y
       letI := seidelFibreAction_continuousSMul k Y
       letI := seidelFibreAction k Z
       letI := seidelFibreAction_continuousSMul k Z
       torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id g
         (fun t y => hg (seidelFibreCharacter k t) y) (seidelRestrictInfinity k Z x)) := by
    intro x
    let := seidelFibreAction k Y
    have := seidelFibreAction_continuousSMul k Y
    let := seidelFibreAction k Z
    have := seidelFibreAction_continuousSMul k Z
    have hc : ∀ y, q (seidelFibreInfinity k Y y) = seidelFibreInfinity k Z (g y) := fun y => by
      rw [seidelFibreInfinity_apply, seidelFibreInfinity_apply, hmk]
    rw [seidelRestrictInfinity_eq, seidelRestrictInfinity_eq]
    exact (torusBorelPullback_factor (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y) q hq
      ((seidelFibreInfinity k Z).comp g)
      (fun t y => (congrArg (seidelFibreInfinity k Z) (hg _ y)).trans
        (seidelFibreInfinity_equivariant k Z t (g y))) hc x).trans
      (torusBorelPullback_factor g (fun t y => hg (seidelFibreCharacter k t) y)
        (seidelFibreInfinity k Z) (seidelFibreInfinity_equivariant k Z) _ _ (fun _ => rfl) x).symm
  refine seidel_eq_of_restrictInfinity k Y _ _ 1 ?_ (seidelGysinZero_restrictZero k Y 1) ?_
    (seidelGysinZero_restrictInfinity k Y 1)
  · rw [eZero, seidelGysinZero_restrictZero, mul_one, mul_one]
    let := seidelFibreAction 0 Y
    have := seidelFibreAction_continuousSMul 0 Y
    let := seidelFibreAction 0 Z
    have := seidelFibreAction_continuousSMul 0 Z
    rw [seidelFibreLoopParameter_def, seidelFibreLoopParameter_def]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id g _
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)
  · rw [eInfinity, seidelGysinZero_restrictInfinity, map_zero]

/-- The pushforward of the unit from the fibre over infinity is natural for maps of Seidel spaces
over the projective line. -/
theorem seidelGysinInfinity_pullback_one {k : ℤ} {Y Z : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (g : C(Y, Z)) (hg : ∀ (t : ℂˣ) y, g (t • y) = t • g y)
    (q : C(SeidelSpace k Y, SeidelSpace k Z)) (hq : ∀ (t : Bool → ℂˣ) x, q (t • x) = t • q x)
    (hmk : ∀ v y, q (seidelMk k v y) = seidelMk k v (g y)) :
    letI := seidelSpaceAction_continuousSMul k Y
    letI := seidelSpaceAction_continuousSMul k Z
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq (seidelGysinInfinity k Z 1) =
      seidelGysinInfinity k Y 1 := by
  have := seidelSpaceAction_continuousSMul k Y
  have := seidelSpaceAction_continuousSMul k Z
  have eZero : ∀ x, seidelRestrictZero k Y
      (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq x) =
      (letI := seidelFibreAction 0 Y
       letI := seidelFibreAction_continuousSMul 0 Y
       letI := seidelFibreAction 0 Z
       letI := seidelFibreAction_continuousSMul 0 Z
       torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id g
         (fun t y => hg (seidelFibreCharacter 0 t) y) (seidelRestrictZero k Z x)) := by
    intro x
    let := seidelFibreAction 0 Y
    have := seidelFibreAction_continuousSMul 0 Y
    let := seidelFibreAction 0 Z
    have := seidelFibreAction_continuousSMul 0 Z
    have hc : ∀ y, q (seidelFibreZero k Y y) = seidelFibreZero k Z (g y) := fun y => by
      rw [seidelFibreZero_apply, seidelFibreZero_apply, hmk]
    rw [seidelRestrictZero_eq, seidelRestrictZero_eq]
    exact (torusBorelPullback_factor (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) q hq
      ((seidelFibreZero k Z).comp g)
      (fun t y => (congrArg (seidelFibreZero k Z) (hg _ y)).trans
        (seidelFibreZero_equivariant k Z t (g y))) hc x).trans
      (torusBorelPullback_factor g (fun t y => hg (seidelFibreCharacter 0 t) y)
        (seidelFibreZero k Z) (seidelFibreZero_equivariant k Z) _ _ (fun _ => rfl) x).symm
  have eInfinity : ∀ x, seidelRestrictInfinity k Y
      (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id q hq x) =
      (letI := seidelFibreAction k Y
       letI := seidelFibreAction_continuousSMul k Y
       letI := seidelFibreAction k Z
       letI := seidelFibreAction_continuousSMul k Z
       torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id g
         (fun t y => hg (seidelFibreCharacter k t) y) (seidelRestrictInfinity k Z x)) := by
    intro x
    let := seidelFibreAction k Y
    have := seidelFibreAction_continuousSMul k Y
    let := seidelFibreAction k Z
    have := seidelFibreAction_continuousSMul k Z
    have hc : ∀ y, q (seidelFibreInfinity k Y y) = seidelFibreInfinity k Z (g y) := fun y => by
      rw [seidelFibreInfinity_apply, seidelFibreInfinity_apply, hmk]
    rw [seidelRestrictInfinity_eq, seidelRestrictInfinity_eq]
    exact (torusBorelPullback_factor (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y) q hq
      ((seidelFibreInfinity k Z).comp g)
      (fun t y => (congrArg (seidelFibreInfinity k Z) (hg _ y)).trans
        (seidelFibreInfinity_equivariant k Z t (g y))) hc x).trans
      (torusBorelPullback_factor g (fun t y => hg (seidelFibreCharacter k t) y)
        (seidelFibreInfinity k Z) (seidelFibreInfinity_equivariant k Z) _ _ (fun _ => rfl) x).symm
  refine seidel_eq_of_restrictZero k Y _ _ 1 ?_ (seidelGysinInfinity_restrictInfinity k Y 1) ?_
    (seidelGysinInfinity_restrictZero k Y 1)
  · rw [eInfinity, seidelGysinInfinity_restrictInfinity, mul_one, mul_one]
    let := seidelFibreAction k Y
    have := seidelFibreAction_continuousSMul k Y
    let := seidelFibreAction k Z
    have := seidelFibreAction_continuousSMul k Z
    refine (map_neg _ _).trans (congrArg Neg.neg ?_)
    rw [seidelFibreLoopParameter_def, seidelFibreLoopParameter_def]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id g _
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)
  · rw [eZero, seidelGysinInfinity_restrictZero, map_zero]

end HodgeAtoms

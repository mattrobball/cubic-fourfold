module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import TauCeti.Topology.Algebra.Projectivization

@[expose] public noncomputable section

open CategoryTheory
open scoped LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The nonzero vectors of `ℂ²`. -/
def SeidelVector : Type := {v : Fin 2 → ℂ // v ≠ 0}

/-- The subspace topology on the nonzero vectors of `ℂ²`. -/
instance seidelVectorTopology : TopologicalSpace SeidelVector :=
  inferInstanceAs (TopologicalSpace {v : Fin 2 → ℂ // v ≠ 0})

/-- The scalar action of `ℂˣ` on the nonzero vectors of `ℂ²`. -/
instance seidelVectorAction : MulAction ℂˣ SeidelVector :=
  inferInstanceAs (MulAction ℂˣ {v : Fin 2 → ℂ // v ≠ 0})

/-- Scale the second coordinate of a nonzero vector of `ℂ²`. -/
def scaleSecondCoordinate (b : ℂˣ) (v : SeidelVector) : SeidelVector :=
  ⟨![v.val 0, (b : ℂ) * v.val 1], fun h => v.property (by
    have h0 : v.val 0 = 0 := congrFun h 0
    have h1 : (b : ℂ) * v.val 1 = 0 := congrFun h 1
    funext i
    fin_cases i
    · exact h0
    · exact (mul_eq_zero.mp h1).resolve_left b.ne_zero)⟩

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]

/-- The action of `ℂˣ` on a type `Y` with a `ℂˣ`-action in which `s` acts by the original
action of `s^k`, through the cocharacter `s ↦ s^k`. -/
abbrev cocharacterTwistAction : MulAction ℂˣ Y := MulAction.compHom Y (zpowGroupHom k : ℂˣ →* ℂˣ)

/-- The Seidel space `E_k(Y)`: the quotient of `(ℂ² ∖ {0}) × Y` by `s · (v, y) = (s v, s^k y)`. -/
@[blueprint "seidel_space"]
def SeidelSpace : Type :=
  letI := cocharacterTwistAction k Y
  TauCeti.BalancedProduct ℂˣ SeidelVector Y

/-- The quotient topology on the Seidel space. -/
instance seidelSpaceTopology : TopologicalSpace (SeidelSpace k Y) :=
  @instTopologicalSpaceQuotient (SeidelVector × Y)
    (@MulAction.orbitRel ℂˣ (SeidelVector × Y) _
      (@Prod.mulAction _ _ _ _ _ (cocharacterTwistAction k Y))) _

variable {Y} in
/-- The class `[y, v]` of a point of the Seidel space. -/
def seidelMk (v : SeidelVector) (y : Y) : SeidelSpace k Y :=
  letI := cocharacterTwistAction k Y
  TauCeti.BalancedProduct.mk ℂˣ v y

variable {Y} in
omit [TopologicalSpace Y] in
/-- The defining relation of the Seidel space. -/
theorem seidelMk_smul (s : ℂˣ) (v : SeidelVector) (y : Y) :
    seidelMk k (s • v) ((s ^ k : ℂˣ) • y) = seidelMk k v y :=
  letI := cocharacterTwistAction k Y
  Quotient.sound ⟨s, rfl⟩

/-- The residual action `(t, b) · [y, (v₁, v₂)] = [t y, (v₁, b v₂)]` of `T × ℂˣ` on the Seidel
space, whose coordinates are indexed by `true` for `T` and `false` for `ℂˣ`. -/
@[blueprint "seidel_space_action"]
instance seidelSpaceAction : MulAction (Bool → ℂˣ) (SeidelSpace k Y) where
  smul t := Quotient.lift (fun p : SeidelVector × Y => seidelMk k (scaleSecondCoordinate (t false) p.1)
    (t true • p.2)) (by
      rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨s, hs⟩
      obtain rfl : s • b = a := congrArg Prod.fst hs
      obtain rfl : (s ^ k : ℂˣ) • y' = y := congrArg Prod.snd hs
      have hv : scaleSecondCoordinate (t false) (s • b) =
          s • scaleSecondCoordinate (t false) b := by
        apply Subtype.ext
        funext i
        fin_cases i
        · rfl
        · exact mul_left_comm (t false : ℂ) (s : ℂ) (b.val 1)
      change seidelMk k (scaleSecondCoordinate (t false) (s • b)) (t true • (s ^ k : ℂˣ) • y') =
        seidelMk k (scaleSecondCoordinate (t false) b) (t true • y')
      rw [hv, smul_comm, seidelMk_smul])
  one_smul x := by
    refine Quotient.inductionOn x fun p => ?_
    change seidelMk k (scaleSecondCoordinate 1 p.1) ((1 : ℂˣ) • p.2) = seidelMk k p.1 p.2
    rw [one_smul]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact one_mul (p.1.val 1)
  mul_smul s t x := by
    refine Quotient.inductionOn x fun p => ?_
    change seidelMk k (scaleSecondCoordinate (s false * t false) p.1) ((s true * t true) • p.2) =
      seidelMk k (scaleSecondCoordinate (s false) (scaleSecondCoordinate (t false) p.1))
        (s true • t true • p.2)
    rw [mul_smul]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact mul_assoc (s false : ℂ) (t false : ℂ) (p.1.val 1)

/-- The residual action on the Seidel space is continuous. -/
@[blueprint "seidel_space_action_continuous"]
theorem seidelSpaceAction_continuousSMul [ContinuousSMul ℂˣ Y] :
    ContinuousSMul (Bool → ℂˣ) (SeidelSpace k Y) := by
  refine ⟨?_⟩
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (f := fun p : SeidelVector × Y => seidelMk k p.1 p.2)
  · exact isQuotientMap_quotient_mk'
  · have hval : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) => p.2.1.val :=
      continuous_subtypeVal.comp continuous_snd.fst
    have h0 : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) =>
        p.2.1.val (0 : Fin 2) :=
      (continuous_apply (0 : Fin 2)).comp hval
    have hfalse : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) =>
        ((p.1 false : ℂˣ) : ℂ) := by
      fun_prop
    have h1 : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) =>
        ((p.1 false : ℂˣ) : ℂ) * p.2.1.val (1 : Fin 2) :=
      hfalse.mul ((continuous_apply (1 : Fin 2)).comp hval)
    have hscale : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) =>
        scaleSecondCoordinate (p.1 false) p.2.1 := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hsmulY : Continuous fun p : (Bool → ℂˣ) × (SeidelVector × Y) =>
        p.1 true • p.2.2 :=
      continuous_smul.comp (((continuous_apply true).comp continuous_fst).prodMk
        continuous_snd.snd)
    exact continuous_quotient_mk'.comp (hscale.prodMk hsmulY)

/-- The projection `[y, v] ↦ [v]` of the Seidel space to the projective line. -/
@[no_expose] def seidelProjection : C(SeidelSpace k Y, ℙ ℂ (Fin 2 → ℂ)) where
  toFun := Quotient.lift (fun p : SeidelVector × Y => Projectivization.mk' ℂ p.1) (by
    rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨s, hs⟩
    obtain rfl : s • b = a := congrArg Prod.fst hs
    exact (Projectivization.mk'_eq_mk'_iff ℂ (s • b) b).mpr ⟨s, rfl⟩)
  continuous_toFun := Continuous.quotient_lift
    (Projectivization.continuous_mk'.comp continuous_fst) _

/-- The vector `(1, 0)`. -/
@[no_expose] def seidelZeroVector : SeidelVector := ⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩

/-- The vector `(0, 1)`. -/
@[no_expose] def seidelInfinityVector : SeidelVector := ⟨![0, 1], fun h => one_ne_zero (congrFun h 1)⟩

/-- The inclusion of the fibre over `[1,0]`. -/
@[blueprint "seidel_fibre_zero", no_expose]
def seidelFibreZero : C(Y, SeidelSpace k Y) where
  toFun y := seidelMk k seidelZeroVector y
  continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- The inclusion of the fibre over `[0,1]`. -/
@[blueprint "seidel_fibre_infinity", no_expose]
def seidelFibreInfinity : C(Y, SeidelSpace k Y) where
  toFun y := seidelMk k seidelInfinityVector y
  continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)


/-- The inclusion of the fibre over `[1,0]` is equivariant for the action of `T × ℂˣ` through the
first coordinate. -/
theorem seidelFibreZero_equivariant (t : Bool → ℂˣ) (y : Y) :
    seidelFibreZero k Y (seidelFibreCharacter 0 t • y) = t • seidelFibreZero k Y y := by
  change seidelMk k seidelZeroVector (seidelFibreCharacter 0 t • y) =
    seidelMk k (scaleSecondCoordinate (t false) seidelZeroVector) (t true • y)
  have hv : scaleSecondCoordinate (t false) seidelZeroVector = seidelZeroVector := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact mul_zero _
  have ht : seidelFibreCharacter 0 t = t true := by
    change t true * t false ^ (-(0 : ℤ)) = t true
    rw [neg_zero, zpow_zero, mul_one]
  rw [hv, ht]

/-- The inclusion of the fibre over `[0,1]` is equivariant for the action of `T × ℂˣ` through the
character `(t, b) ↦ t b^(-k)`. -/
theorem seidelFibreInfinity_equivariant (t : Bool → ℂˣ) (y : Y) :
    seidelFibreInfinity k Y (seidelFibreCharacter k t • y) = t • seidelFibreInfinity k Y y := by
  change seidelMk k seidelInfinityVector (seidelFibreCharacter k t • y) =
    seidelMk k (scaleSecondCoordinate (t false) seidelInfinityVector) (t true • y)
  have hv : scaleSecondCoordinate (t false) seidelInfinityVector =
      t false • seidelInfinityVector := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (mul_zero _).symm
    · rfl
  have ht : t true • y = ((t false) ^ k : ℂˣ) • (seidelFibreCharacter k t • y) := by
    rw [← mul_smul]
    congr 1
    change t true = t false ^ k * (t true * t false ^ (-k))
    rw [mul_comm (t true), ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  rw [hv, ht, seidelMk_smul]

end

end HodgeAtoms

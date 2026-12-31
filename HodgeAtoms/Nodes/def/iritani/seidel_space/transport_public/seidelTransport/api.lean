module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelFibreCharacter_zero_shear
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.Category.ModuleCat.Algebra

public noncomputable section

namespace HodgeAtoms

/-- The transport isomorphism, as an algebra homomorphism, is the transport homomorphism. -/
theorem seidelTransport_toAlgHom (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    (seidelTransport k Y).toAlgHom = seidelTransportHom k Y :=
  rfl

/-- The substitution `f(λ, z) ↦ f(λ - k z, z)` of equivariant parameters, with `true` indexing `λ`
and `false` indexing `z`. -/
def seidelParameterShift (k : ℤ) : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
  MvPolynomial.aeval fun i =>
    if i then MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false
    else MvPolynomial.X false

/-- The parameter homomorphism at `k` preserves multiplication. -/
theorem seidelTransport_parameterHom_mul (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (a b : MvPolynomial Bool ℂ) :
    (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (a * b)) =
      (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) a) *
      (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) b) := by
  have hMulInst : MulHomClass (MvPolynomial Bool ℂ →ₐ[ℂ]
      Subalgebra.center ℂ (SeidelFibreCohomology k Y)) (MvPolynomial Bool ℂ)
      (Subalgebra.center ℂ (SeidelFibreCohomology k Y)) := by infer_instance
  exact @map_mul _ _ _ _ _ _ hMulInst _ _ _

/-- The shifted first parameter class plus `k` times the second coordinate class is the
first coordinate class, for the fibre action at `k`. -/
theorem seidelTransport_parameterHom_shift_add (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        (seidelParameterShift k (MvPolynomial.X true))).val) +
      (k : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) := by
  have hAddInst : AddMonoidHomClass (MvPolynomial Bool ℂ →ₐ[ℂ]
      Subalgebra.center ℂ (SeidelFibreCohomology k Y)) (MvPolynomial Bool ℂ)
      (Subalgebra.center ℂ (SeidelFibreCohomology k Y)) := by infer_instance
  have hshiftT : seidelParameterShift k (MvPolynomial.X true) =
      MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false := by
    simp [seidelParameterShift]
  have hC : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.C (k : ℂ))).val) =
      algebraMap ℂ (SeidelFibreCohomology k Y) (k : ℂ) :=
    congrArg Subtype.val (AlgHom.commutes
      (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)) (k : ℂ))
  have h2 : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        (seidelParameterShift k (MvPolynomial.X true))).val) +
      ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        (MvPolynomial.C (k : ℂ) * MvPolynomial.X false)).val) =
      ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X true)).val) := by
    have hadd : (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (seidelParameterShift k (MvPolynomial.X true) +
            MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) =
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (seidelParameterShift k (MvPolynomial.X true))) +
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) :=
      @map_add _ _ _ _ _ _ (@AddMonoidHomClass.toAddHomClass _ _ _ _ _ _ hAddInst)
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)) _ _
    have h1 : (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (seidelParameterShift k (MvPolynomial.X true))) +
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) =
      (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X true)) :=
      hadd.symm.trans (congrArg _ (by rw [hshiftT, sub_add_cancel]))
    exact congrArg Subtype.val h1
  haveI : MulHomClass (MvPolynomial Bool ℂ →ₐ[ℂ]
      Subalgebra.center ℂ (SeidelFibreCohomology k Y)) (MvPolynomial Bool ℂ)
      (Subalgebra.center ℂ (SeidelFibreCohomology k Y)) := by infer_instance
  rw [seidelTransport_parameterHom_mul] at h2
  have h2' : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        (seidelParameterShift k (MvPolynomial.X true))).val) +
      ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (MvPolynomial.C (k : ℂ))).val *
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X false)).val) =
      ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X true)).val) := h2
  have hXf : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X false)).val) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)) :=
    congrArg Subtype.val (@torusBorelParameterHom_X Bool Y _ _
      (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) false)
  have hXt : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X true)).val) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) :=
    congrArg Subtype.val (@torusBorelParameterHom_X Bool Y _ _
      (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) true)
  rw [hC, ← Algebra.smul_def, hXf, hXt] at h2'
  exact h2'

/-- Transport of the first coordinate class is the first coordinate class plus
`(-k)` times the second coordinate class. -/
theorem seidelTransport_parameterHom_apply_true (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    seidelTransport k Y
        ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (MvPolynomial.X true)).val) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) +
      (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)) := by
  have hT : ∀ x : SeidelFibreCohomology 0 Y,
      seidelTransport k Y x = seidelTransportHom k Y x := by
    intro x
    exact DFunLike.congr_fun (seidelTransport_toAlgHom k Y) x
  have eshearT : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (seidelTorusShear k) =
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k) := by
    ext t
    simp [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.zpow_apply,
      Pi.evalMonoidHom_apply, seidelTorusShear_apply_true, seidelFibreCharacter_apply]
  have hcontFpow : Continuous (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false ^ (-k)) :=
    (continuous_apply false).fun_zpow (-k)
  have hpcT := @torusBorelPullback_characterClass Bool Bool Y Y _ _ _
    (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) _
    (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y) (seidelTorusShear k)
    (seidelTorusShear_continuous k) (ContinuousMap.id Y)
    (fun t y => by
      change seidelFibreCharacter k t • y =
        seidelFibreCharacter 0 (seidelTorusShear k t) • y
      rw [seidelFibreCharacter_zero_shear])
    (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true)
  have hstep1 : seidelTransport k Y
        ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (MvPolynomial.X true)).val) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (seidelTorusShear k))
        ((continuous_apply true).comp (seidelTorusShear_continuous k))) := by
    have hXt : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (MvPolynomial.X true)).val) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
          (continuous_apply true)) :=
      congrArg Subtype.val (@torusBorelParameterHom_X Bool Y _ _
        (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y) true)
    rw [hT, hXt, seidelTransportHom_def, hpcT]
  have hclass_congr : ∀ {χ θ : (Bool → ℂˣ) →* ℂˣ} (hχ : Continuous ⇑χ) (hθ : Continuous ⇑θ),
      χ = θ → (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) χ hχ) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) θ hθ) := by
    intro χ θ hχ hθ e
    cases e
    rfl
  have hstep2 : (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (seidelTorusShear k))
        ((continuous_apply true).comp (seidelTorusShear_continuous k))) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) +
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k)) hcontFpow) := by
    have e1 : (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (seidelTorusShear k))
          ((continuous_apply true).comp (seidelTorusShear_continuous k))) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
            (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k))
          ((continuous_apply true).mul hcontFpow)) :=
      hclass_congr _ _ eshearT
    have hmul : (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
            (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k))
          ((continuous_apply true).mul hcontFpow)) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
          (continuous_apply true)) +
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k)) hcontFpow) :=
      @torusBorelCharacterClass_mul Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) _ _ (continuous_apply true) hcontFpow
        ((continuous_apply true).mul hcontFpow)
    exact e1.trans hmul
  have hz : (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k)) hcontFpow) =
      (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)) :=
    @torusBorelCharacterClass_zpow Bool Y _ _ (seidelFibreAction k Y)
      (seidelFibreAction_continuousSMul k Y) _ (continuous_apply false) (-k) hcontFpow
  have hstep3 : (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) +
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) ^ (-k)) hcontFpow) =
      (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)) +
      (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)) :=
    congrArg₂ _ rfl hz
  exact (hstep1.trans hstep2).trans hstep3

/-- Transport of a coordinate parameter class is the corresponding shifted parameter
class, for every coordinate. -/
theorem seidelTransport_parameterHom_X_apply (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (i : Bool) :
    seidelTransport k Y
        ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (MvPolynomial.X i)).val) =
      (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y)
        (seidelParameterShift k (MvPolynomial.X i))).val := by
  have hT : ∀ x : SeidelFibreCohomology 0 Y,
      seidelTransport k Y x = seidelTransportHom k Y x := by
    intro x
    exact DFunLike.congr_fun (seidelTransport_toAlgHom k Y) x
  cases i with
  | false =>
    have hshiftF : seidelParameterShift k (MvPolynomial.X false) = MvPolynomial.X false := by
      simp [seidelParameterShift]
    have eshearF : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (seidelTorusShear k) =
        Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false := by
      ext t
      simp [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, seidelTorusShear_apply_false]
    have hpc := @torusBorelPullback_characterClass Bool Bool Y Y _ _ _
      (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) _
      (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y) (seidelTorusShear k)
      (seidelTorusShear_continuous k) (ContinuousMap.id Y)
      (fun t y => by
        change seidelFibreCharacter k t • y =
          seidelFibreCharacter 0 (seidelTorusShear k t) • y
        rw [seidelFibreCharacter_zero_shear])
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)
    have hX0 : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (MvPolynomial.X false)).val) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
          (continuous_apply false)) :=
      congrArg Subtype.val (@torusBorelParameterHom_X Bool Y _ _
        (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y) false)
    have hXk : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (MvPolynomial.X false)).val) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
          (continuous_apply false)) :=
      congrArg Subtype.val (@torusBorelParameterHom_X Bool Y _ _
        (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) false)
    rw [hshiftF, hX0, hT, hXk, seidelTransportHom_def, hpc]
    congr 1
  | true =>
    have hcast : (((-k : ℤ)) : ℂ) = -(k : ℂ) := by simp
    have hCcalc : ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y)
          (seidelParameterShift k (MvPolynomial.X true))).val) =
        (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
          (continuous_apply true)) +
        (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
          (continuous_apply false)) := by
      calc ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
            (seidelFibreAction_continuousSMul k Y)
            (seidelParameterShift k (MvPolynomial.X true))).val) =
          ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
            (seidelFibreAction_continuousSMul k Y)
            (seidelParameterShift k (MvPolynomial.X true))).val) +
            (k : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
              (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
              (continuous_apply false)) +
            (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
              (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
              (continuous_apply false)) := by
            rw [hcast, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        _ = (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
              (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
              (continuous_apply true)) +
            (((-k : ℤ)) : ℂ) • (@torusBorelCharacterClass Bool Y _ _ (seidelFibreAction k Y)
              (seidelFibreAction_continuousSMul k Y) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
              (continuous_apply false)) :=
          congrArg₂ _ (seidelTransport_parameterHom_shift_add k Y) rfl
    exact (seidelTransport_parameterHom_apply_true k Y).trans hCcalc.symm

end HodgeAtoms

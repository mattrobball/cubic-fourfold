module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

/-- Pairing the center Gysin pushforward of an odd-degree constant Borel class with the
localized unit vanishes. -/
@[blueprint "HodgeAtoms.masterBorelSupportGysin_snd_snd_odd_unit"]
theorem masterBorelSupportGysin_snd_snd_odd_unit
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k : ℕ), Odd k →
      ∀ a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Zc[X.over, I]) k,
      masterLocalizedPairing X I r hr hcodim g
        (borelLoopToRational F[X, I] (Polynomial.C
          ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2
            (DirectSum.lof ℂ ℕ (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Zc[X.over, I]) j : Type))
              k a))))
        (borelLoopToRational F[X, I] (Polynomial.C 1)) = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k hk a
  let Sgys := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
  let Wcls : BorelCohomologyRing F[X, I] ℂ :=
    Sgys.2.2 (DirectSum.lof ℂ ℕ (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Zc[X.over, I]) j : Type)) k a)
  have hd : Odd (k + 2 * r) := by
    obtain ⟨t, ht⟩ := hk
    exact ⟨t + r, by omega⟩
  obtain ⟨ξ, hξ⟩ :=
    masterBorelSupportGysin_snd_snd_lof (R := ℂ) X.over I r hr hcodim g k a
  let ξF : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] (k + 2 * r) :=
    cast (by rfl) ξ
  have hW : Wcls = DirectSum.of (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] j : Type)) (k + 2 * r) ξF := by
    change Sgys.2.2 (DirectSum.lof ℂ ℕ (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Zc[X.over, I]) j : Type)) k a) =
      DirectSum.of (fun j : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] j : Type)) (k + 2 * r) ξF
    rw [hξ, DirectSum.lof_eq_of]
    rfl
  have hbp : borelLoopParity F[X, I] (Polynomial.C Wcls) = -Polynomial.C Wcls := by
    rw [borelLoopParity_apply]
    rw [show Polynomial.map (borelCohomologyParity F[X, I]).toRingHom (Polynomial.C Wcls) =
        Polynomial.C (borelCohomologyParity F[X, I] Wcls) by simp]
    rw [hW, borelCohomologyParity_of, hd.neg_one_pow, neg_one_smul, ← hW]
    rw [Polynomial.C_neg]
  have hWpar : localizedBorelLoopParity F[X, I]
      (borelLoopToRational F[X, I] (Polynomial.C Wcls)) =
    -borelLoopToRational F[X, I] (Polynomial.C Wcls) := by
    rw [borelLoopToRational_apply, localizedBorelLoopParity_tmul, hbp, TensorProduct.tmul_neg]
  let oneL : L[X, I] := borelLoopToRational F[X, I] (Polynomial.C 1)
  have hone_par : localizedBorelLoopParity F[X, I] oneL = oneL := by
    have h1 : oneL = 1 := by
      change borelLoopToRational F[X, I] (Polynomial.C 1) = 1
      rw [borelLoopToRational_apply, Polynomial.C_1]
      exact Algebra.TensorProduct.one_def.symm
    rw [h1]
    exact (localizedBorelLoopParity F[X, I]).map_one
  have hpair := masterLocalizedPairing_parity X I r hr hcodim g
    (borelLoopToRational F[X, I] (Polynomial.C Wcls)) oneL
  rw [hWpar, hone_par] at hpair
  have hneg : masterLocalizedPairing X I r hr hcodim g
      (-(borelLoopToRational F[X, I] (Polynomial.C Wcls))) oneL =
      - masterLocalizedPairing X I r hr hcodim g
        (borelLoopToRational F[X, I] (Polynomial.C Wcls)) oneL := by
    rw [map_neg, LinearMap.neg_apply]
  rw [hneg] at hpair
  have hchar : (2 : ℂ) • masterLocalizedPairing X I r hr hcodim g
      (borelLoopToRational F[X, I] (Polynomial.C Wcls)) oneL = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hpair]
    exact neg_add_cancel _
  have h2 := congrArg (fun y : A => (2 : ℂ)⁻¹ • y) hchar
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h2
  exact h2

end HodgeAtoms

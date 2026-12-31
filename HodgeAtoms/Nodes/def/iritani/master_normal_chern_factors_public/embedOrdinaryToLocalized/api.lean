module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import all HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import Mathlib.Algebra.GradedMonoid

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Unfolding formulas for `embedOrdinaryToLocalized`, `masterNormalFactorZNeg`, and
`masterNormalFactorXt`. -/
theorem embedOrdinaryToLocalized_spec :
    (∀ (F : Type) [TopologicalSpace F] (a : OrdinaryCohomologyRing F ℂ),
      letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
      letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
      embedOrdinaryToLocalized F a =
        trivialActionLocalizedHom F (fun _ _ => rfl) (1 ⊗ₜ[ℂ] a)) ∧
    (∀ (F : Type) [TopologicalSpace F] (r : ℕ)
      (ch : Fin (r + 1) → OrdinaryCohomologyRing F ℂ) (c : ℤ),
      letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
      letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
      masterNormalFactorZNeg F r ch c =
        ∑ i : Fin (r + 1),
          embedOrdinaryToLocalized F (ch i) *
            (-(localizedLambda F) + (c : ℂ) • localizedZ F) ^ (r - i.1)) ∧
    (∀ (X : Over S) (I : X.left.IdealSheafData)
      {model : Σ G : Grp (Over S), ModObj G.X Pline}
      (g : degenerationGeometry X I model) (c : ℤ),
      letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
        Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
      letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
        trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
      let D : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
        DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
          (masterExceptionalDivisorClass X I g)
      masterNormalFactorXt X I g c =
        -(embedOrdinaryToLocalized (ComplexPoint Bl[X,I]) D) +
          localizedLambda (ComplexPoint Bl[X,I]) + (c : ℂ) • localizedZ (ComplexPoint Bl[X,I])) := by
  refine ⟨fun F _ a => rfl, fun F _ r ch c => rfl, fun X I _ g c => ?_⟩
  unfold masterNormalFactorXt
  simp

/-- The embedding of a pure ordinary class of degree `n` into the localized loop ring is
homogeneous of loop degree `n`. -/
theorem embedOrdinaryToLocalized_of_mem_degree (F : Type) [TopologicalSpace F] (n : ℕ)
    (α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    embedOrdinaryToLocalized F
        (DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) n α) ∈
      localizedBorelLoopDegree F ℂ (n : ℤ) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  rw [(embedOrdinaryToLocalized_spec).1 F,
    (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).1]
  apply localizedBorelLoopDegree_one
  refine (mem_borelLoopGrading_iff F n _).mpr ?_
  intro j k hjk
  by_cases hj : j = 0
  · subst hj
    simp only [Polynomial.coeff_C_zero]
    have hid := ordinaryToBorelCohomology_apply_of F (fun _ _ => rfl) n α
    rw [hid]
    exact DirectSum.of_eq_of_ne n k _ (show k ≠ n by omega)
  · simp [Polynomial.coeff_C, hj]

/-- The weight `-1` Chern polynomial factor is homogeneous of loop degree `2r` when the
ordinary Chern classes `ch i` are pure of degree `2i`. -/
theorem masterNormalFactorZNeg_mem_degree (F : Type) [TopologicalSpace F] (r : ℕ)
    (ch : Fin (r + 1) → OrdinaryCohomologyRing F ℂ)
    (hch : ∀ i : Fin (r + 1), ∃ α : (TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.1),
      ch i = DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.1) α)
    (c : ℤ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    masterNormalFactorZNeg F r ch c ∈ localizedBorelLoopDegree F ℂ (2 * (r : ℤ)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hlam : localizedLambda F ∈ localizedBorelLoopDegree F ℂ 2 := by
    rw [localizedLambda_def]
    exact localizedBorelLoopDegree_algebraMap_mem F (MvPolynomial.X true) 1
      (MvPolynomial.isHomogeneous_X ℂ true)
  have hz : localizedZ F ∈ localizedBorelLoopDegree F ℂ 2 := by
    rw [localizedZ_def]
    exact localizedBorelLoopDegree_algebraMap_mem F (MvPolynomial.X false) 1
      (MvPolynomial.isHomogeneous_X ℂ false)
  have ht : (-(localizedLambda F) + (c : ℂ) • localizedZ F) ∈
      localizedBorelLoopDegree F ℂ 2 :=
    add_mem (neg_mem hlam) (Submodule.smul_mem _ _ hz)
  rw [(embedOrdinaryToLocalized_spec).2.1 F r ch c]
  apply sum_mem
  intro i _
  obtain ⟨α, hα⟩ := hch i
  rw [hα]
  have h2 : (-(localizedLambda F) + (c : ℂ) • localizedZ F) ^ (r - i.1) ∈
      localizedBorelLoopDegree F ℂ (2 * ((r - i.1 : ℕ) : ℤ)) := by
    have h := SetLike.pow_mem_graded (r - i.1) ht
    have hcast : (r - i.1) • (2 : ℤ) = 2 * ((r - i.1 : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; ring
    rwa [hcast] at h
  have h := SetLike.mul_mem_graded (embedOrdinaryToLocalized_of_mem_degree F (2 * i.1) α) h2
  have hdeg : ((2 * i.1 : ℕ) : ℤ) + 2 * ((r - i.1 : ℕ) : ℤ) = 2 * (r : ℤ) := by
    have hi := i.2
    omega
  rwa [hdeg] at h

/-- The exceptional-line Chern factor on the strict transform is homogeneous of loop
degree `2`. -/
theorem masterNormalFactorXt_mem_degree (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    masterNormalFactorXt X I g c ∈ localizedBorelLoopDegree (ComplexPoint Bl[X,I]) ℂ 2 := by
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hlam : localizedLambda (ComplexPoint Bl[X,I]) ∈
      localizedBorelLoopDegree (ComplexPoint Bl[X,I]) ℂ 2 := by
    rw [localizedLambda_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint Bl[X,I])
      (MvPolynomial.X true) 1 (MvPolynomial.isHomogeneous_X ℂ true)
  have hz : localizedZ (ComplexPoint Bl[X,I]) ∈
      localizedBorelLoopDegree (ComplexPoint Bl[X,I]) ℂ 2 := by
    rw [localizedZ_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint Bl[X,I])
      (MvPolynomial.X false) 1 (MvPolynomial.isHomogeneous_X ℂ false)
  rw [(embedOrdinaryToLocalized_spec).2.2 X I g c]
  have hembed := embedOrdinaryToLocalized_of_mem_degree (ComplexPoint Bl[X,I]) 2
    (masterExceptionalDivisorClass X I g)
  have hcast : ((2 : ℕ) : ℤ) = 2 := by norm_num
  rw [hcast] at hembed
  exact add_mem (add_mem (neg_mem hembed) hlam) (Submodule.smul_mem _ _ hz)

end HodgeAtoms

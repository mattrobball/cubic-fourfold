module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Stack.IntegralSubstack

/-- The coefficient, at an integral substack of a scheme stack, of the rational
cycle given by an integral cycle on the scheme is the value of that cycle at
some point of the scheme, the generic point of the substack. -/
theorem cartier_scheme_stack_basis_coeff {K : Type u} [Field K]
    (T : Scheme.{u}) (pT : T ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pT]
    (hI : IsSeparatedDMFiniteType
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT)))) (a : ℤ)
    (c : Stacks.Chow.cyclesOfDimension (Stacks.Chow.fieldChowSituation K) pT a)
    (D : {W : IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT))) //
      W.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}) :
    ∃ (x : T) (ξ : StackPoints (schemeStack T)),
      ξ = StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) x ∧
      (∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) D.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t ∧
        IsRepresentableWith (HoldsViaSome @Surjective) t ∧
        closure ({ξ} : Set (StackPoints (schemeStack T))) =
          Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT))) D.1.W).left))) ∧
      ((rationalCycleBasisComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT))) hI a).choose.symm
        ((1 : ℚ) ⊗ₜ[ℤ]
          ((exists_addEquiv_cyclesOfDimension_schemeStack T a).choose).symm
          ((AddEquiv.addSubgroupCongr (tauCeti_cycles_eq pT a)).symm c))) D =
        ((c.1 x : ℤ) : ℚ) := by
  classical
  have heC := (rationalCycleBasisComparison
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT)))
    ⟨hI.1, hI.2.1, hI.2.2⟩ a).choose_spec
  obtain ⟨U, t, het, hsurj⟩ := D.1.etaleAtlas_exists
  obtain ⟨ξ, α0, hξ, huniq, _, _⟩ := heC D U t het hsurj
  obtain ⟨x, hx⟩ : ∃ x : T, StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) x = ξ :=
    (isHomeomorph_stackPointsOfScheme_id T).surjective ξ
  refine ⟨x, ξ, hx.symm, ⟨U, t, het, hsurj, hξ⟩, ?_⟩
  subst hx
  set α := ((exists_addEquiv_cyclesOfDimension_schemeStack T a).choose).symm
    ((AddEquiv.addSubgroupCongr (tauCeti_cycles_eq pT a)).symm c) with hα
  have hcoeff := cartier_pointCoeff_eq_apply ⟨hI.1, hI.2.1, hI.2.2⟩ a _ heC D _
    ⟨U, t, het, hsurj, hξ⟩
    ((rationalCycleBasisComparison
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map pT))) hI a).choose.symm
      ((1 : ℚ) ⊗ₜ[ℤ] α))
  rw [← hcoeff, LinearEquiv.apply_symm_apply]
  have h := (exists_addEquiv_cyclesOfDimension_schemeStack T a).choose_spec α x
  rw [hα, AddEquiv.apply_symm_apply] at h
  refine (rationalCyclePointCoefficient_tmul _ _ _).trans ?_
  refine (mul_one _).trans ?_
  exact congrArg (fun n : ℤ => (n : ℚ)) h.symm

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_pushforward
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_linearity
import Mathlib.Algebra.Module.Rat

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

theorem cohomologyFunTotal_comp {K : Type} [CommRing K] {B : TopCat}
    (y : DirectSum ℕ (fun j => ↥(Cohomology K B j))) :
    cohomologyFunTotal (cohomologyInvTotal y) = y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of q x => rw [cohomologyInvTotal_of, cohomologyFunTotal_of, cohomologyModelFun_invFun]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)

/-- A relation after capping to a common degree gives a relation among
the original pushforwards with the corresponding powers of the base class. -/
theorem virtualBorelPushforward_cap_relation
    (l : Hβ(TopCat.of B) 2) (a : Cohomology ℤ X 2)
    (ha : complexIntegralClass X 2 a = (TopCat.singularCohomologyMap p 2).hom l)
    (α : DirectSum ℕ (Hβ(X))) (m : ℕ) {ι : Type*} (s : Finset ι) (r : ι → ℕ) (c : ι → ℚ)
    (z : ι → ∀ i : ℕ, Homology ℚ X (2 * (m + i)))
    (hz : ∀ j ∈ s, ∀ i < r j, z j i = rationalCapTwo X (m + i) a (z j (i + 1)))
    (h : ∑ j ∈ s, c j • z j 0 = 0) :
    ∑ j ∈ s, (c j : ℂ) • ((cohomologyFunTotal.comp (cupL l))^[r j]
      (virtualBorelPushforward ℂ b (2 * (m + r j)) o p
        (qToCHomology X _ (z j (r j))) α)) = 0 := by
  let V := fun (j : ι) (i : ℕ) =>
    virtualBorelPushforward ℂ b (2 * (m + i)) o p (qToCHomology X _ (z j i)) α
  let T := cohomologyFunTotal.comp (cupL l)
  have step (j : ι) (hj : j ∈ s) (i : ℕ) (hi : i < r j) : V j i = T (V j (i + 1)) := by
    have e := virtualBorelPushforward_cap_degree_two b o p
      (show 2 + 2 * (m + i) = 2 * (m + i + 1) by omega)
      (qToCHomology X _ (z j (i + 1))) l α
    dsimp only [V, T, LinearMap.comp_apply]
    rw [hz j hj i hi, qToCHomology_rationalCapTwo, ha]
    exact (cohomologyFunTotal_comp _).symm.trans (congrArg cohomologyFunTotal e)
  have iter (j : ι) (hj : j ∈ s) (i : ℕ) (hi : i ≤ r j) : T^[i] (V j i) = V j 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ← step j hj i hi, ih (by omega)]
  letI : Module ℚ ((CChains X).homology (2 * (m + 0))) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ ((CChains X).homology (2 * (m + 0))) :=
    IsScalarTower.of_compHom ℚ ℂ _
  let P : Homology ℂ X (2 * (m + 0)) →ₗ[ℂ] DirectSum ℕ (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) :=
    { toFun := fun w => virtualBorelPushforward ℂ b _ o p w α
      map_add' := fun u v => virtualBorelPushforward_add_class ℂ b _ o p u v α
      map_smul' := fun t u => virtualBorelPushforward_smul_class ℂ b _ o p t u α }
  have hs (t : ℚ) (w : Homology ℚ X (2 * (m + 0))) :
      qToCHomology X _ (t • w) = (t : ℂ) • qToCHomology X _ w :=
    (qToCHomology X (2 * (m + 0))).map_smul t w
  let Q : Homology ℚ X (2 * (m + 0)) →+ DirectSum ℕ (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) :=
    { toFun := fun w => P (qToCHomology X _ w)
      map_zero' := (congrArg P (map_zero _)).trans (map_zero P)
      map_add' := fun u v => (congrArg P (map_add _ u v)).trans (map_add P _ _) }
  calc
    _ = ∑ j ∈ s, Q (c j • z j 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      change (c j : ℂ) • T^[r j] (V j (r j)) = _
      rw [iter j hj _ le_rfl]
      exact ((congrArg P (hs (c j) (z j 0))).trans (P.map_smul _ _)).symm
    _ = 0 := by rw [← map_sum, h, map_zero]

end HodgeAtoms

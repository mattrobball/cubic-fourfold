module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- **Coefficient transport for a degree-two cap.** Let `M` be a compact Hausdorff
`n`-manifold (`n ≥ 2`) with a homological orientation `oM`, let `u` be a lifted integral
degree-two cohomology class whose singular cap product with the fundamental class of `oM`
is a lifted integral homology class `x` in degree `n - 2`, and let `x` also denote its
image in the standard integral homology model. Then the Poincaré dual of that standard
class, cast from degree `n - (n - 2)` to degree `2`, equals the standard image of `u`:
the inverse `cochainModelComparison` applied to the map induced by
`singularCochainULiftIso`. -/
@[blueprint "oriented_tube_thom_poincare_dual_cap_standard"]
theorem orientedTubeThomPoincareDual_capStandard_rankTwo
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M]
    (oM : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (u : (TopCat.of M).singularCohomology ZZ ℤ ZZ 2)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj ZZ).obj
      (TopCat.of M))
    (hcap : ((TopCat.of M).singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom 2 (n - 2) n (by omega) u).hom
        (oM.fundamentalClass (Module.finrank_fin_fun ℝ)) = x) :
    Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
        (by omega : n - (n - 2) = 2))
        (poincareDual ℤ n M oM (n - 2) (Nat.sub_le n 2)
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - 2)).hom x)) =
      (cochainModelComparison ℤ (TopCat.of M) 2).inv
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1 2).hom
          u) := by
  have h1 := eulerZeroLocusCapRankTwoCapStandard (TopCat.of M) 2 (n - 2) n (by omega) u
    (oM.fundamentalClass (Module.finrank_fin_fun ℝ))
  rw [hcap] at h1
  have hfund :
      (generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 (TopCat.of M) n
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) n).hom
            (oM.fundamentalClass (Module.finrank_fin_fun ℝ))) =
        coefficientFundamentalClass ℤ n M oM :=
    (coefficientFundamentalClass_value ℤ n M oM).symm
  rw [hfund] at h1
  have huniq := poincareDualExistsUnique ℤ n M oM (n - 2) (Nat.sub_le n 2)
    ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - 2)).hom x)
  have hPD : standardCapCohomologyLinear ℤ (TopCat.of M) (n - (n - 2)) (n - 2)
      (poincareDual ℤ n M oM (n - 2) (Nat.sub_le n 2)
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - 2)).hom x))
      (Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
          (congrArg (fun j => Homology ℤ (TopCat.of M) j)
            (Nat.sub_add_cancel (Nat.sub_le n 2)).symm))
        (coefficientFundamentalClass ℤ n M oM)) =
      (TauCeti.uliftIntHomologyIso (TopCat.of M) (n - 2)).hom x :=
    poincareDual_spec ℤ n M oM (n - 2) (Nat.sub_le n 2) _
  have hEq : poincareDual ℤ n M oM (n - 2) (Nat.sub_le n 2)
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - 2)).hom x) =
      Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
          (by omega : 2 = n - (n - 2)))
        ((cochainModelComparison ℤ (TopCat.of M) 2).inv
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1 2).hom
            u)) :=
    huniq.unique hPD h1.symm
  have hcastcancel : ∀ {α β : Type} (h : α = β) (y : α), Eq.mp h.symm (Eq.mp h y) = y := by
    intro α β h y
    cases h
    rfl
  rw [hEq, hcastcancel]

end HodgeAtoms

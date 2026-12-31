module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.center
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOne

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The cap product with the last variable is the cap product with the top Chern class. -/
theorem totalCap_chernEval_top (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ} (hr : r ≠ 0)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r]
    (k : ℤ) (a : ℚ) (α : chowGroup C sX k) :
    totalCap C sX r (chernEval C sX E (MvPolynomial.X (⟨r - 1, by omega⟩ : Fin r)))
        (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) k (a ⊗ₜ α)) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) (k - r)
        (a ⊗ₜ GenuineChern.chernCap C r sX E k (Fin.last r) α) := by
  have hX : chernEval C sX E (MvPolynomial.X (⟨r - 1, by omega⟩ : Fin r)) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent r (totalChern C sX E r) := by
    rw [chernEval_eq, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X,
      Finsupp.mapDomain_single, ite_eq_left rfl]
    have hp : ((Nat.succPNat (r - 1) : ℕ+) : ℕ) = r := by
      rw [Nat.succPNat_coe]; omega
    refine congrArg (fun c => (1 : ℚ) ⊗ₜ[ℤ] c) ?_
    refine (chernPolynomialClass_X_some C sX E (Nat.succPNat (r - 1))).trans ?_
    rw [hp, totalChernClassOfModule_eq_totalChern C sX E r]
  have hc : TotalChowClass.componentAddHom C sX r
      (TotalChowClass.homComponent r (totalChern C sX E r)) = totalChern C sX E r r := by
    refine (TotalChowClass.homComponent_apply _ _ _).trans ?_
    rw [ite_eq_left rfl]
  rw [hX, totalCap_tmul, hc, rationalChowCap_of_tmul, one_mul]
  refine congrArg _ (congrArg (fun z => a ⊗ₜ[ℤ] z) ?_)
  exact eq_of_heq (Stacks.WeilDeRham.chowCohomologyCap_totalChern_heq C sX E r (Fin.last r) k α)

/-- Self-intersection formula along a test map `g : V ⟶ X`: pushing forward from `Z ×_X V` to `V`
and applying the Gysin map of `i : Z ⟶ X` is the top Chern class of the normal sheaf. -/
@[blueprint "scheme_grr.self_intersection"]
theorem selfIntersection (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ} (hr : r ≠ 0)
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (N : Z.Modules) (eN : N ≅ dualSheaf (conormalModule i))
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj N)] :
    regularGysinAlong C sX i hreg g ∘ₗ
        rationalProperChowPushforward C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX)
          (f := pullback.snd i g) (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) =
      totalCap C (pullback.fst i g ≫ i ≫ sX) r (chernEval C (pullback.fst i g ≫ i ≫ sX)
        ((Scheme.Modules.pullback (pullback.fst i g)).obj N)
        (MvPolynomial.X (⟨r - 1, by omega⟩ : Fin r))) := by
  have := hreg.isFiniteLocallyFreeOfRank_conormalModule
  have r1 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj (dualSheaf (conormalModule i))) r :=
    @isFiniteLocallyFreeOfRank_pullback_obj _ _ (pullback.fst i g) _ r
      (isFiniteLocallyFreeOfRank_dualSheaf' (conormalModule i) r)
  let e := (Scheme.Modules.pullback (pullback.fst i g)).mapIso eN
  have r2 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj N) r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e.symm r1
  refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a α =>
    rw [rationalProperChowPushforward_of_tmul, regularGysinAlong_of_tmul,
      totalCap_chernEval_top C _ _ hr k a α]
    refine congrArg _ (congrArg (fun z => a ⊗ₜ[ℤ] z) ?_)
    exact (regularNormalGysinClass_cap_push C sX i hreg g _ k α).trans
      (GenuineChern.chernCap_congr C _ r e k _ α).symm

end HodgeAtoms.SchemeGRR

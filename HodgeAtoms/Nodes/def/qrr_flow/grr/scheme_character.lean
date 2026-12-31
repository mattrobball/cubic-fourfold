module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_chern
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.chern_eval
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.product_cap
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.newton_cap
import HodgeAtoms.Nodes.«def».singular_chern_character.newton_weighted_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistFormula
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.PowerSeries.ChernCharacter

/-! # The Chern character on the stack of a scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)

namespace HodgeAtoms

open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

open scoped TensorProduct IsMulCommutative
open SchemeGRR
open Stacks.Chow (rationalChowCap gysinSystemOfInvertible totalChernClassOfModule
  TotalChowClass chernPolynomialClass chernPolynomialClass_X_some)

/-- A weighted homogeneous polynomial in Chern operators acts on the
scheme by capping with the component of its weight. -/
theorem qrrFlowGRRScheme_weighted (Z : Over B₀) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : Z.left.Modules)
    [IsFiniteLocallyFree.{0,0,0} N]
    (e : Nonempty ((E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N))
    (P : MvPolynomial (Fin r) ℚ) (l : ℕ)
    (hp : P.IsWeightedHomogeneous (fun i : Fin r => i.val + 1) l)
    (m : ℤ) (x : rationalChowGroup (schemeOverStack Z).X m) :
    qrrFlowGRRScheme Z Z.hom rfl (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))
      (chernPolynomialOperation (schemeOverStack Z) hZ E r hr P l m x)) =
    totalCap C₀ Z.hom l (chernEval C₀ Z.hom N P)
      (qrrFlowGRRScheme Z Z.hom rfl (DirectSum.lof ℚ ℤ _ m x)) := by
  classical
  let Y := schemeOverStack Z
  let F := qrrFlowGRRScheme Z Z.hom rfl
  let w := fun i : Fin r => i.val + 1
  let c := fun i : Fin r => chernOperationTotal Y hZ E r hr (w i)
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range c)) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hZ E E r r hr hr (w a) (w b)
  let ev := MvPolynomial.aeval (R := ℚ) (fun i : Fin r =>
    (⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range c)))
  let cap := fun k (p : MvPolynomial (Fin r) ℚ) => totalCap C₀ Z.hom k (chernEval C₀ Z.hom N p)
  let G := fun k => rationalChowGroup Y.X k
  let Good := fun (p : MvPolynomial (Fin r) ℚ) (k : ℕ) =>
    ∀ (d : ℤ) (u : G d), ∃ v : G (d - (k : ℤ)),
      (ev p).val (DirectSum.lof ℚ ℤ G d u) = DirectSum.lof ℚ ℤ G _ v ∧
      F (DirectSum.lof ℚ ℤ G _ v) = cap k p (F (DirectSum.lof ℚ ℤ G d u))
  have hX (i : Fin r) (z : CH[Y]) : F (c i z) = cap (w i) (MvPolynomial.X i) (F z) := by
    have hx : chernEval C₀ Z.hom N (MvPolynomial.X i) =
        (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent (w i) (totalChernClassOfModule C₀ Z.hom N) := by
      rw [chernEval_eq, MvPolynomial.support_X, Finset.sum_singleton,
        MvPolynomial.coeff_X_same, Finsupp.mapDomain_single]
      change (1 : ℚ) ⊗ₜ[ℤ] chernPolynomialClass C₀ Z.hom N
        (MvPolynomial.X (some (Nat.succPNat i.val))) = _
      rw [chernPolynomialClass_X_some]
      rfl
    dsimp only [cap]
    rw [hx, totalCap_tmul]
    change _ = rationalChowCap C₀ (gysinSystemOfInvertible C₀) Z.hom (w i)
      ((1 : ℚ) ⊗ₜ[ℤ] (TotalChowClass.homComponent (w i)
        (totalChernClassOfModule C₀ Z.hom N)) (w i)) (F z)
    rw [TotalChowClass.homComponent_apply, ite_eq_left rfl]
    exact qrrFlowGRRScheme_chern Z Z.hom rfl hZ E r hr N e (w i) z
  have step (p : MvPolynomial (Fin r) ℚ) (k : ℕ) (i : Fin r) (ih : Good p k) :
      Good (p * MvPolynomial.X i) (k + w i) := by
    have hc : cap (k + w i) (p * MvPolynomial.X i) =
        cap k p * cap (w i) (MvPolynomial.X i) := by
      dsimp only [cap]
      rw [totalCap_chernEval_mul]
      refine Finset.sum_eq_single_of_mem (k, w i) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
      rintro ⟨a,b⟩ hab hne
      have hab' : a + b = k + w i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb : b ≠ w i := by
        intro h
        exact hne (Prod.ext (show a = k by omega) h)
      rw [totalCap_chernEval_eq_zero_of_isWeightedHomogeneous C₀ Z.hom N
        (MvPolynomial.isWeightedHomogeneous_X ℚ w i) hb, mul_zero]
    intro d u
    let t := chernOperationsDMStacks Y hZ E r hr (w i) d u
    have ht : c i (DirectSum.lof ℚ ℤ G d u) = DirectSum.lof ℚ ℤ G _ t :=
      chernOperationTotal_lof Y hZ E r hr (w i) d u
    obtain ⟨v, hv, hv'⟩ := ih _ t
    rw [show d - ((k + w i : ℕ) : ℤ) = d - (w i : ℤ) - (k : ℤ) by omega]
    refine ⟨v, ?_, ?_⟩
    · rw [map_mul, Subalgebra.coe_mul, mul_apply_eq_comp]
      have hxi : (ev (MvPolynomial.X i)).val = c i := by simp [ev]
      rw [hxi, ht, hv]
    · rw [hc, mul_apply_eq_comp, ← hX, ht, hv']
  have hmono (a : ℚ) (b : Fin r →₀ ℕ) :
      Good (MvPolynomial.monomial b a) (Finsupp.weight w b) := by
    induction b using Finsupp.induction_add_single_one with
    | zero =>
      rw [map_zero, ← MvPolynomial.C_apply]
      intro d u
      have hc : cap 0 (MvPolynomial.C a) = a • (1 : Module.End ℚ _) := by
        have h1 : chernEval C₀ Z.hom N (1 : MvPolynomial (Fin r) ℚ) =
            (1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C₀ Z.hom) := by
          rw [chernEval_eq]
          simp
        dsimp only [cap]
        rw [← mul_one (MvPolynomial.C a), chernEval_C_mul, totalCap_smul, h1, totalCap_tmul]
        exact congrArg (a • ·) (Stacks.WeilDeRham.rationalChowCap_one_zero C₀ Z.hom)
      rw [show d - ((0 : ℕ) : ℤ) = d by omega]
      refine ⟨a • u, ?_, ?_⟩
      · simp [ev, Algebra.algebraMap_eq_smul_one]
      · rw [hc, map_smul, map_smul]
        rfl
    | add_single_one i b ih =>
      rw [MvPolynomial.monomial_add_single, pow_one, map_add, Finsupp.weight_single, one_smul]
      exact step _ _ i ih
  have hg : Good P l := by
    induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero =>
      intro d u
      refine ⟨0, by simp, ?_⟩
      have hz : chernEval C₀ Z.hom N (0 : MvPolynomial (Fin r) ℚ) = 0 := by simp [chernEval_eq]
      dsimp only [cap]
      rw [hz, totalCap_eq, map_zero, map_zero, map_zero, map_zero]
      rfl
    | add p q _ _ ih jh =>
      intro d u
      obtain ⟨v,hv,hv'⟩ := ih d u
      obtain ⟨t,ht,ht'⟩ := jh d u
      refine ⟨v+t, ?_, ?_⟩
      · rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, hv, ht, map_add]
      · rw [map_add, map_add, hv', ht']
        dsimp only [cap]
        rw [chernEval_add, totalCap_add, LinearMap.add_apply]
    | monomial b a hb =>
      rw [← hb]
      exact hmono a b
  obtain ⟨v,hv,hv'⟩ := hg m x
  rw [chernPolynomialOperation_apply]
  change F (DirectSum.lof ℚ ℤ G _ (DirectSum.component ℚ ℤ G (m - (l : ℤ))
    ((ev P).val (DirectSum.lof ℚ ℤ G m x)))) = _
  rw [hv, DirectSum.component.lof_self]
  exact hv'

/-- On the stack of a scheme `Z` the Chern character of a bundle `E` is the Chern character of the
sheaf which `E` gives on `Z`. -/
theorem qrrFlowGRRScheme_character (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : Z.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N]
    (e : Nonempty ((E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N)) (l : ℕ) (z : CH[schemeOverStack Z]) :
    qrrFlowGRRScheme Z s h (qrrFlowGRRCharacterTotal hZ E r hr l z) =
      Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) s l
        (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ s N l) (qrrFlowGRRScheme Z s h z) := by
  subst h
  have hN : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} N r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e.some
      (isFiniteLocallyFreeOfRank_of_forall_rank_eq _ r (hr _))
  let P := TauCeti.chernCharacterPolynomial r l
  have hp : P.IsWeightedHomogeneous (fun i : Fin r => i.val + 1) l := by
    dsimp only [P]
    rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial]
    exact (newtonMvPolynomial_isWeightedHomogeneous ℚ r l).C_mul _
  have hc : totalCap C₀ Z.hom l (chernEval C₀ Z.hom N P) =
      rationalChowCap C₀ (gysinSystemOfInvertible C₀) Z.hom l
        (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ Z.hom N l) := by
    have hf : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    dsimp only [P]
    rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial, chernEval_C_mul,
      totalCap_smul, totalCap_chernEval_newtonMvPolynomial, inv_smul_smul₀ hf]
  let F := qrrFlowGRRScheme Z Z.hom rfl
  rw [← hc]
  suffices hh : F ∘ₗ qrrFlowGRRCharacterTotal hZ E r hr l =
      totalCap C₀ Z.hom l (chernEval C₀ Z.hom N P) ∘ₗ F from LinearMap.congr_fun hh z
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, qrrFlowGRRCharacterTotal_lof,
    (dmStackChernCharacter_def _ hZ).1]
  exact qrrFlowGRRScheme_weighted Z hZ E r hr N e P l hp m x

end HodgeAtoms

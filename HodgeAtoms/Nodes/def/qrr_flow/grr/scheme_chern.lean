module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.NonconstantRankRelations

import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_raw_powers
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_push_relation
import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import Mathlib.LinearAlgebra.Dual.Lemmas

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct MonoidalCategory
namespace HodgeAtoms
open Stack
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
set_option quotPrecheck false in
local notation "CS[" s "]" => DirectSum ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ s j)

/-- On the stack of a scheme `Z` the `l`-th Chern class operation of a bundle `E` is the
`l`-th Chern class operation of the sheaf which `E` gives on `Z`. -/
theorem qrrFlowGRRScheme_chern (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : Z.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N]
    (e : Nonempty ((E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N)) (l : ℕ)
    (z : DirectSum ℤ (fun m => rationalChowGroup (schemeOverStack Z).X m)) :
    qrrFlowGRRScheme Z s h (chernOperationTotal (schemeOverStack Z) hZ E r hr l z) =
      Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) s l
        ((1 : ℚ) ⊗ₜ[ℤ] (Stacks.Chow.totalChernClassOfModule C₀ s N) l)
        (qrrFlowGRRScheme Z s h z) := by
  subst h
  let Y := schemeOverStack Z
  let F := qrrFlowGRRScheme Z Z.hom rfl
  let A := fun i : ℕ => Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀)
    Z.hom i ((1 : ℚ) ⊗ₜ[ℤ] (Stacks.Chow.totalChernClassOfModule C₀ Z.hom N) i)
  let M := E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩
  have hM : IsFiniteLocallyFreeOfRank.{0,0,0} M.obj r :=
    isFiniteLocallyFreeOfRank_of_forall_rank_eq M r (hr _)
  have : IsFiniteLocallyFree.{0,0,0} M.obj := hM.isFiniteLocallyFree
  have he := Stacks.Chow.totalChernClassOfModule_congr C₀ Z.hom e.some
  suffices hh : F ∘ₗ chernOperationTotal Y hZ E r hr l = A l ∘ₗ F from LinearMap.congr_fun hh z
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, chernOperationTotal_lof]
  by_cases hl : l ≤ r
  · apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro φ
    rw [map_sub, sub_eq_zero]
    apply (algebraMap ℚ ℂ).injective
    let D := (Algebra.linearMap ℚ ℂ).comp φ
    let P := fun k => (D.comp F).comp (DirectSum.lof ℚ ℤ _ k)
    let Q := fun (i : ℕ) (k : ℤ) (u : rationalChowGroup Y.X k) =>
      D (A i (F (DirectSum.lof ℚ ℤ _ k u)))
    refine qrrFlowSegrePairing Y hZ E r hr P Q ?_ ?_ l hl m x
    · intro k u
      have hA : A 0 = 1 := by
        dsimp only [A]
        rw [Stacks.Chow.totalChernClassOfModule_apply_zero]
        exact Stacks.WeilDeRham.rationalChowCap_one_zero C₀ Z.hom
      dsimp only [Q]
      rw [hA]
      rfl
    intro n hn hnr k u
    refine qrrFlowHyperplane Y hZ E r hr Q (by intros; simp only [Q, map_zero]) n hn hnr k u ?_
    obtain ⟨X, hX, hft, f, hf, L, hL, hL1, q, hq, y, hy⟩ :=
      qrrFlowGRRScheme_rawPowers Z hZ E r hr (by omega) M.obj ⟨Iso.refl _⟩ k u
    have hv := qrrFlowGRRScheme_pushRelation Z M.obj r (by omega) X f L hL1 q y (n - 1)
    have hd := congrArg D hv
    rw [map_sum, map_zero] at hd
    refine Eq.trans (Finset.sum_congr rfl ?_) hd
    intro i hi
    dsimp only [Q, F, A]
    rw [hy, ← he]
  · have hz : A l = 0 := by
      dsimp only [A]
      rw [← he, Stacks.Chow.totalChernClassOfModule_eq_totalChern C₀ Z.hom M.obj r,
        Stacks.Chow.totalChern_apply_of_lt _ _ _ _ (Nat.lt_of_not_ge hl),
        TensorProduct.tmul_zero, map_zero]
    rw [chernOperationRankBound Y hZ E r hr l (Nat.lt_of_not_ge hl), map_zero, map_zero, hz]
    rfl

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import Mathlib.Order.SuccPred.Fin
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedRelativeTensorUnitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_pull_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_e_line_bundle_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_a_zero_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_d_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_iter_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_top_identity_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators MonoidalCategory

namespace HodgeAtoms.Stack

universe u

private theorem twistWhitneyPointAux {K : Type u} [Field K] :        ∀ (W : StackOver (Spec (CommRingCat.of K)))
            (hW : IsDeligneMumford W.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack W ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack W)
            (E₁ E₂ E₃ : StackFiniteLocallyFreeModule W.X) (r₁ r₂ r₃ : ℕ)
            (hE₁ : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (E₁.pullback x).rank t = r₁)
            (hE₂ : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (E₂.pullback x).rank t = r₂)
            (hE₃ : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (E₃.pullback x).rank t = r₃)
            (f : stackFiniteLocallyFree_toEtale E₁ ⟶ stackFiniteLocallyFree_toEtale E₂)
            (g : stackFiniteLocallyFree_toEtale E₂ ⟶ stackFiniteLocallyFree_toEtale E₃)
            (w : f ≫ g = 0) (hs : (ShortComplex.mk f g w).ShortExact)
            (kk : ℕ) (d : ℤ) (δ : rationalChowGroup W.X d),
            chernOperationsDMStacks W hW E₂ r₂ hE₂ kk d δ =
              ∑ i : Fin (kk + 1), cast (congrArg (rationalChowGroup W.X)
                  (show d - ((kk - i.val : ℕ) : ℤ) - (i.val : ℤ) = d - (kk : ℤ) by
                    have hi := i.isLt; omega))
                (chernOperationsDMStacks W hW E₁ r₁ hE₁ i.val (d - ((kk - i.val : ℕ) : ℤ))
                  (chernOperationsDMStacks W hW E₃ r₃ hE₃ (kk - i.val) d δ)) := by
  intro W hW E₁ E₂ E₃ r₁ r₂ r₃ hE₁ hE₂ hE₃ f g w hs kk d δ
  have htot := ((chernOperations_whitney W hW).2 E₁ E₂ E₃ r₁ r₂ r₃ hE₁ hE₂ hE₃
    f g w hs).1 kk
  have htotFin : chernOperationTotal W hW E₂ r₂ hE₂ kk =
      ∑ i : Fin (kk + 1), chernOperationTotal W hW E₁ r₁ hE₁ i.val *
        chernOperationTotal W hW E₃ r₃ hE₃ (kk - i.val) := by
    rw [htot, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => chernOperationTotal W hW E₁ r₁ hE₁ a *
        chernOperationTotal W hW E₃ r₃ hE₃ b) kk, ← Fin.sum_univ_eq_sum_range]
  have happly := LinearMap.congr_fun htotFin
    (DirectSum.lof ℚ ℤ (fun d' => rationalChowGroup W.X d') d δ)
  rw [chernOperationTotal_lof, LinearMap.sum_apply] at happly
  simp only [mul_apply_eq_comp, LinearMap.comp_apply, chernOperationTotal_lof] at happly
  have hlof_cast : ∀ {a b : ℤ} (h : a = b) (y : rationalChowGroup W.X a),
      DirectSum.lof ℚ ℤ (fun d' => rationalChowGroup W.X d') b
          (cast (congrArg (rationalChowGroup W.X) h) y) =
        DirectSum.lof ℚ ℤ (fun d' => rationalChowGroup W.X d') a y := by
    intro a b h y
    cases h
    rfl
  have hcomp := congrArg (DirectSum.component ℚ ℤ
    (fun d' => rationalChowGroup W.X d') (d - (kk : ℤ))) happly
  rw [map_sum] at hcomp
  have hterm : ∀ i : Fin (kk + 1), DirectSum.component ℚ ℤ
        (fun d' => rationalChowGroup W.X d') (d - (kk : ℤ))
      (DirectSum.lof ℚ ℤ (fun d' => rationalChowGroup W.X d')
        ((d - ((kk - i.val : ℕ) : ℤ)) - (i.val : ℤ))
        (chernOperationsDMStacks W hW E₁ r₁ hE₁ i.val (d - ((kk - i.val : ℕ) : ℤ))
          (chernOperationsDMStacks W hW E₃ r₃ hE₃ (kk - i.val) d δ))) =
      cast (congrArg (rationalChowGroup W.X)
          (show (d - ((kk - i.val : ℕ) : ℤ)) - (i.val : ℤ) = d - (kk : ℤ) by
            have hi := i.isLt; omega))
        (chernOperationsDMStacks W hW E₁ r₁ hE₁ i.val (d - ((kk - i.val : ℕ) : ℤ))
          (chernOperationsDMStacks W hW E₃ r₃ hE₃ (kk - i.val) d δ)) := by
    intro i
    rw [← hlof_cast (show (d - ((kk - i.val : ℕ) : ℤ)) - (i.val : ℤ) =
        d - (kk : ℤ) by have hi := i.isLt; omega)
      (chernOperationsDMStacks W hW E₁ r₁ hE₁ i.val (d - ((kk - i.val : ℕ) : ℤ))
        (chernOperationsDMStacks W hW E₃ r₃ hE₃ (kk - i.val) d δ)),
      ← LinearMap.comp_apply, DirectSum.component_comp_lof_same, LinearMap.id_apply]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hcomp
  have hleft : DirectSum.component ℚ ℤ (fun d' => rationalChowGroup W.X d')
        (d - (kk : ℤ))
      (DirectSum.lof ℚ ℤ (fun d' => rationalChowGroup W.X d') (d - (kk : ℤ))
        (chernOperationsDMStacks W hW E₂ r₂ hE₂ kk d δ)) =
      chernOperationsDMStacks W hW E₂ r₂ hE₂ kk d δ := by
    rw [← LinearMap.comp_apply, DirectSum.component_comp_lof_same, LinearMap.id_apply]
  rw [hleft] at hcomp
  exact hcomp

private theorem twistCommIterAux {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M N : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) N] :
    ∀ (e : ℕ) (t : ℤ) (z : rationalChowGroup Z.X t),
      cast (congrArg (rationalChowGroup Z.X) (show t - (e : ℤ) - 1 = (t - 1) - (e : ℤ) by omega))
        (firstChernChowOperation Z hZ M (t - (e : ℤ))
          (firstChernChowOperationIter Z hZ N e t z)) =
      firstChernChowOperationIter Z hZ N e (t - 1) (firstChernChowOperation Z hZ M t z) := by
  have hcast_cast : ∀ {Z : StackInGroupoids.{u}} {a b c : ℤ} (h₁ : a = b) (h₂ : b = c)
      (h₃ : a = c) (x : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h₂) (cast (congrArg (rationalChowGroup Z) h₁) x) =
        cast (congrArg (rationalChowGroup Z) h₃) x := by
    intro Z a b c h₁ h₂ h₃ x
    cases h₁
    cases h₂
    rfl
  have hcast_inj : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z a) (y : rationalChowGroup Z b),
      cast (congrArg (rationalChowGroup Z) h) x = y →
      x = cast (congrArg (rationalChowGroup Z) h.symm) y := by
    intro Z a b h x y hh
    cases h
    exact hh
  have hcast_zero : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b),
      cast (congrArg (rationalChowGroup Z) h) (0 : rationalChowGroup Z a) = 0 := by
    intro Z a b h
    cases h
    rfl
  have hcast_eq : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h₁ h₂ : a = b)
      (x : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h₁) x =
        cast (congrArg (rationalChowGroup Z) h₂) x := by
    intro Z a b h₁ h₂ x
    rfl
  have hcast_add : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
      (x y : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h) (x + y) =
        cast (congrArg (rationalChowGroup Z) h) x + cast (congrArg (rationalChowGroup Z) h) y := by
    intro Z a b h x y
    cases h
    rfl
  have hcast_map_gen : ∀ {Z Z' : StackInGroupoids.{u}} {Ff : ℤ → ℤ} {a b : ℤ} (h : a = b)
      (φ : ∀ t : ℤ, rationalChowGroup Z t →ₗ[ℚ] rationalChowGroup Z' (Ff t))
      (y : rationalChowGroup Z a),
      φ b (cast (congrArg (rationalChowGroup Z) h) y) =
        cast (congrArg (rationalChowGroup Z') (congrArg Ff h)) (φ a y) := by
    intro Z Z' Ff a b h φ y
    cases h
    rfl
  have hIterZero : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M 0 t x =
        cast (congrArg (rationalChowGroup Z.X) h) x := by
    intro Z hZ M _ t h x
    have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
        ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
            rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
          cast (congrArg (rationalChowGroup Z.X) hab) y := by
      intro a b hab y
      cases hab
      rfl
    simp only [firstChernChowOperationIter]
    exact hid h x
  have hIterSucc : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (k : ℕ) (t : ℤ) (h : t - (k : ℤ) - 1 = t - ((k + 1 : ℕ) : ℤ))
      (x : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M (k + 1) t x =
        cast (congrArg (rationalChowGroup Z.X) h)
          (firstChernChowOperation Z hZ M (t - (k : ℤ))
            (firstChernChowOperationIter Z hZ M k t x)) := by
    intro Z hZ M _ k t h x
    have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
        ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
            rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
          cast (congrArg (rationalChowGroup Z.X) hab) y := by
      intro a b hab y
      cases hab
      rfl
    simp only [firstChernChowOperationIter, LinearMap.comp_apply]
    exact hid h _
  have hIterIdx : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      {n₁ n₂ : ℕ} (h : n₁ = n₂) (t : ℤ) (z : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M n₂ t z =
        cast (congrArg (rationalChowGroup Z.X) (congrArg (fun n : ℕ => t - (n : ℤ)) h))
          (firstChernChowOperationIter Z hZ M n₁ t z) := by
    intro Z hZ M _ n₁ n₂ h t z
    cases h
    rfl

  intro e
  induction e with
  | zero =>
    intro t z
    have h1 : firstChernChowOperationIter Z hZ N 0 (t - 1)
        (firstChernChowOperation Z hZ M t z) =
        cast (congrArg (rationalChowGroup Z.X)
            (show t - 1 = t - 1 - ((0 : ℕ) : ℤ) by omega))
          (firstChernChowOperation Z hZ M t z) :=
      hIterZero hZ N (t - 1) (show t - 1 = (t - 1) - ((0 : ℕ) : ℤ) by omega) (firstChernChowOperation Z hZ M t z)
    rw [h1, hIterZero hZ N t (show t = t - ((0 : ℕ) : ℤ) by omega) z,
      hcast_map_gen (show t = t - ((0 : ℕ) : ℤ) by omega)
        (fun s => firstChernChowOperation Z hZ
          M s) z]
    exact hcast_cast (show t - 1 = (t - ((0 : ℕ) : ℤ)) - 1 by omega)
      (show (t - ((0 : ℕ) : ℤ)) - 1 = (t - 1) - ((0 : ℕ) : ℤ) by omega)
      (show t - 1 = (t - 1) - ((0 : ℕ) : ℤ) by omega)
      (firstChernChowOperation Z hZ M t z)
  | succ e ih =>
    intro t z
    have hcomm := firstChernChowOperation_commutativity Z hZ
      M N (t - (e : ℤ))
      (firstChernChowOperationIter Z hZ N e t z)
    have haih : firstChernChowOperation Z hZ M
        (t - (e : ℤ)) (firstChernChowOperationIter Z hZ N e t z) =
        cast (congrArg (rationalChowGroup Z.X)
            (show (t - 1) - (e : ℤ) = t - (e : ℤ) - 1 by omega))
          (firstChernChowOperationIter Z hZ N e (t - 1)
            (firstChernChowOperation Z hZ M
              t z)) :=
      hcast_inj (show t - (e : ℤ) - 1 = (t - 1) - (e : ℤ) by omega) _ _ (ih t z)
    have hsuccR : firstChernChowOperationIter Z hZ N (e + 1) (t - 1)
        (firstChernChowOperation Z hZ M t z) =
        cast (congrArg (rationalChowGroup Z.X)
            (show (t - 1) - (e : ℤ) - 1 = (t - 1) - ((e + 1 : ℕ) : ℤ) by
              push_cast; omega))
          (firstChernChowOperation Z hZ N ((t - 1) - (e : ℤ))
            (firstChernChowOperationIter Z hZ N e (t - 1)
              (firstChernChowOperation Z hZ M
                t z))) :=
      hIterSucc hZ N e (t - 1)
        (show (t - 1) - (e : ℤ) - 1 = (t - 1) - ((e + 1 : ℕ) : ℤ) by push_cast; omega)
        (firstChernChowOperation Z hZ M t z)
    rw [hsuccR, hIterSucc hZ N e t
        (show t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ) by push_cast; omega) z,
      hcast_map_gen (show t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ) by push_cast; omega)
        (fun s => firstChernChowOperation Z hZ M s)
        (firstChernChowOperation Z hZ N (t - (e : ℤ))
          (firstChernChowOperationIter Z hZ N e t z)),
      hcomm, haih,
      hcast_map_gen (show (t - 1) - (e : ℤ) = t - (e : ℤ) - 1 by omega)
        (fun s => firstChernChowOperation Z hZ N s)
        (firstChernChowOperationIter Z hZ N e (t - 1)
          (firstChernChowOperation Z hZ M t z))]
    exact Eq.trans (congrArg (cast (congrArg (rationalChowGroup Z.X)
                    (show t - ((e + 1 : ℕ) : ℤ) - 1 = (t - 1) - ((e + 1 : ℕ) : ℤ) by push_cast; omega)))
                        (hcast_cast (show ((t - 1) - (e : ℤ)) - 1 = (t - (e : ℤ) - 1) - 1 by omega)
                          (show (t - (e : ℤ) - 1) - 1 = (t - ((e + 1 : ℕ) : ℤ)) - 1 by push_cast; omega)
                          (show ((t - 1) - (e : ℤ)) - 1 = (t - ((e + 1 : ℕ) : ℤ)) - 1 by push_cast; omega)
                          (firstChernChowOperation Z hZ N ((t - 1) - (e : ℤ))
                            (firstChernChowOperationIter Z hZ N e (t - 1) (firstChernChowOperation Z hZ M t z)))))
                  (hcast_cast (show ((t - 1) - (e : ℤ)) - 1 = (t - ((e + 1 : ℕ) : ℤ)) - 1 by push_cast; omega)
                    (show (t - ((e + 1 : ℕ) : ℤ)) - 1 = (t - 1) - ((e + 1 : ℕ) : ℤ) by push_cast; omega)
                    (show ((t - 1) - (e : ℤ)) - 1 = (t - 1) - ((e + 1 : ℕ) : ℤ) by push_cast; omega)
                    (firstChernChowOperation Z hZ N ((t - 1) - (e : ℤ))
                      (firstChernChowOperationIter Z hZ N e (t - 1) (firstChernChowOperation Z hZ M t z))))

private theorem twistRankOneAux {K : Type u} [Field K]
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (F' : StackFiniteLocallyFreeModule Z.X)
    (hF' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = 1)
    (L' : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L']
    (E' : StackFiniteLocallyFreeModule Z.X)
    (hE' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = 1)
    (he : Nonempty (stackFiniteLocallyFree_toEtale E' ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Z.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj
            (stackFiniteLocallyFree_toEtale F'))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj L'))))
    (m : ℤ) (γ : rationalChowGroup Z.X m) :
    chernOperationsDMStacks Z hZ E' 1 hE' 1 m γ =
      ∑ i : Fin (1 + 1), cast (congrArg (rationalChowGroup Z.X)
          (show m - (i.val : ℤ) - (((1 : ℕ) - i.val : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by
            have hi := i.isLt; omega))
        (firstChernChowOperationIter Z hZ L' ((1 : ℕ) - i.val) (m - (i.val : ℤ))
          (chernOperationsDMStacks Z hZ F' 1 hF' i.val m γ)) := by
  have hcast_cast : ∀ {Z : StackInGroupoids.{u}} {a b c : ℤ} (h₁ : a = b) (h₂ : b = c)
      (h₃ : a = c) (x : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h₂) (cast (congrArg (rationalChowGroup Z) h₁) x) =
        cast (congrArg (rationalChowGroup Z) h₃) x := by
    intro Z a b c h₁ h₂ h₃ x
    cases h₁
    cases h₂
    rfl
  have hcast_inj : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z a) (y : rationalChowGroup Z b),
      cast (congrArg (rationalChowGroup Z) h) x = y →
      x = cast (congrArg (rationalChowGroup Z) h.symm) y := by
    intro Z a b h x y hh
    cases h
    exact hh
  have hcast_zero : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b),
      cast (congrArg (rationalChowGroup Z) h) (0 : rationalChowGroup Z a) = 0 := by
    intro Z a b h
    cases h
    rfl
  have hcast_eq : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h₁ h₂ : a = b)
      (x : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h₁) x =
        cast (congrArg (rationalChowGroup Z) h₂) x := by
    intro Z a b h₁ h₂ x
    rfl
  have hcast_add : ∀ {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
      (x y : rationalChowGroup Z a),
      cast (congrArg (rationalChowGroup Z) h) (x + y) =
        cast (congrArg (rationalChowGroup Z) h) x + cast (congrArg (rationalChowGroup Z) h) y := by
    intro Z a b h x y
    cases h
    rfl
  have hcast_map_gen : ∀ {Z Z' : StackInGroupoids.{u}} {Ff : ℤ → ℤ} {a b : ℤ} (h : a = b)
      (φ : ∀ t : ℤ, rationalChowGroup Z t →ₗ[ℚ] rationalChowGroup Z' (Ff t))
      (y : rationalChowGroup Z a),
      φ b (cast (congrArg (rationalChowGroup Z) h) y) =
        cast (congrArg (rationalChowGroup Z') (congrArg Ff h)) (φ a y) := by
    intro Z Z' Ff a b h φ y
    cases h
    rfl
  have hIterZero : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M 0 t x =
        cast (congrArg (rationalChowGroup Z.X) h) x := by
    intro Z hZ M _ t h x
    have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
        ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
            rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
          cast (congrArg (rationalChowGroup Z.X) hab) y := by
      intro a b hab y
      cases hab
      rfl
    simp only [firstChernChowOperationIter]
    exact hid h x
  have hIterSucc : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (k : ℕ) (t : ℤ) (h : t - (k : ℤ) - 1 = t - ((k + 1 : ℕ) : ℤ))
      (x : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M (k + 1) t x =
        cast (congrArg (rationalChowGroup Z.X) h)
          (firstChernChowOperation Z hZ M (t - (k : ℤ))
            (firstChernChowOperationIter Z hZ M k t x)) := by
    intro Z hZ M _ k t h x
    have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
        ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
            rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
          cast (congrArg (rationalChowGroup Z.X) hab) y := by
      intro a b hab y
      cases hab
      rfl
    simp only [firstChernChowOperationIter, LinearMap.comp_apply]
    exact hid h _
  have hIterIdx : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      {n₁ n₂ : ℕ} (h : n₁ = n₂) (t : ℤ) (z : rationalChowGroup Z.X t),
      firstChernChowOperationIter Z hZ M n₂ t z =
        cast (congrArg (rationalChowGroup Z.X) (congrArg (fun n : ℕ => t - (n : ℤ)) h))
          (firstChernChowOperationIter Z hZ M n₁ t z) := by
    intro Z hZ M _ n₁ n₂ h t z
    cases h
    rfl
  obtain ⟨eE⟩ := he
  haveI hFet : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale F') :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hZ.1 F' 1 hF')
  haveI hEet : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E') :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hZ.1 E' 1 hE')
  haveI hFL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Z.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Z.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Z.X).hom).obj
            (stackFiniteLocallyFree_toEtale F'))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Z.X).hom).obj L'))) := by
    haveI h1 : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.X.toSchPseudofunctor))
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).hom).obj
          (stackFiniteLocallyFree_toEtale F')) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Z.X).hom
        (stackFiniteLocallyFree_toEtale F') (hM := hFet)
    haveI h2 : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.X.toSchPseudofunctor))
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).hom).obj L') :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Z.X).hom L'
        (hM := inferInstance)
    exact isInvertible_restrictScalars_of_isIso (structureSheafComparison Z.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing Z.X.toSchPseudofunctor)
        (M := (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).hom).obj
          (stackFiniteLocallyFree_toEtale F'))
        (N := (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).hom).obj L'))
  have hF1 : chernOperationsDMStacks Z hZ F' 1 hF' 1 m γ =
      firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale F') m γ :=
    (((chernOperationsPart3ELineBundleFormula Z hZ
      (stackFiniteLocallyFree_toEtale F')).2 F' hF' ⟨Iso.refl _⟩) m γ).1
  have hE1 : chernOperationsDMStacks Z hZ E' 1 hE' 1 m γ =
      firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale E') m γ :=
    (((chernOperationsPart3ELineBundleFormula Z hZ
      (stackFiniteLocallyFree_toEtale E')).2 E' hE' ⟨Iso.refl _⟩) m γ).1
  have hisoE : firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale E') m γ =
      firstChernChowOperation Z hZ
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).inv).obj
          (TauCeti.SheafOfModules.tensorProduct
            (structureSheafCommRing Z.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Z.X).hom).obj
              (stackFiniteLocallyFree_toEtale F'))
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Z.X).hom).obj L'))) m γ :=
    LinearMap.congr_fun (firstChernChowOperation_iso Z hZ
      (stackFiniteLocallyFree_toEtale E') _ eE m) γ
  have hadd : firstChernChowOperation Z hZ
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Z.X).inv).obj
          (TauCeti.SheafOfModules.tensorProduct
            (structureSheafCommRing Z.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Z.X).hom).obj
              (stackFiniteLocallyFree_toEtale F'))
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Z.X).hom).obj L'))) m γ =
      firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale F') m γ +
        firstChernChowOperation Z hZ L' m γ :=
    LinearMap.congr_fun (firstChernChowOperation_tensor_additivity Z hZ
      (stackFiniteLocallyFree_toEtale F') L' m) γ
  have hAF0 : cast (congrArg (rationalChowGroup Z.X)
        (show m - ((0 : ℕ) : ℤ) = m by omega))
      (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ) = γ :=
    chernOperationsPart3AZeroIdentity Z hZ F' 1 hF' m γ
  have hcF0 : chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ =
      cast (congrArg (rationalChowGroup Z.X)
        (show m = m - ((0 : ℕ) : ℤ) by omega)) γ :=
    hcast_inj (show m - ((0 : ℕ) : ℤ) = m by omega) _ _ hAF0
  have hiter0F : firstChernChowOperationIter Z hZ L' 0 (m - ((0 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ) =
      cast (congrArg (rationalChowGroup Z.X)
        (show m = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)) γ := by
    rw [hcF0, hIterZero hZ L' (m - ((0 : ℕ) : ℤ))
      (show m - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega) _]
    exact hcast_cast (show m = m - ((0 : ℕ) : ℤ) by omega)
      (show m - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)
      (show m = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega) γ
  have hiter1F : firstChernChowOperationIter Z hZ L' 1 (m - ((0 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ) =
      cast (congrArg (rationalChowGroup Z.X)
        (show m - 1 = m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by push_cast; omega))
        (firstChernChowOperation Z hZ L' m γ) := by
    rw [hIterSucc hZ L' 0 (m - ((0 : ℕ) : ℤ))
        (show m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 =
          m - ((0 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) by push_cast; omega)
        (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ), hiter0F,
      hcast_map_gen (show m = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)
        (fun t => firstChernChowOperation Z hZ L' t) γ]
    exact hcast_cast (show m - 1 = m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 by omega)
      (show m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 =
        m - ((0 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) by push_cast; omega)
      (show m - 1 = m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by push_cast; omega)
      (firstChernChowOperation Z hZ L' m γ)
  have hterm0 : cast (congrArg (rationalChowGroup Z.X)
        (show m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega))
      (firstChernChowOperationIter Z hZ L' 1 (m - ((0 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ)) =
      cast (congrArg (rationalChowGroup Z.X)
        (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega))
        (firstChernChowOperation Z hZ L' m γ) := by
    rw [hiter1F]
    exact hcast_cast (show m - 1 = m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by
        push_cast; omega)
      (show m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega)
      (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega)
      (firstChernChowOperation Z hZ L' m γ)
  have hterm1 : cast (congrArg (rationalChowGroup Z.X)
        (show m - (1 : ℤ) - ((0 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega))
      (firstChernChowOperationIter Z hZ L' 0 (m - 1)
        (chernOperationsDMStacks Z hZ F' 1 hF' 1 m γ)) =
      cast (congrArg (rationalChowGroup Z.X)
        (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega))
        (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale F') m γ) := by
    rw [hIterZero hZ L' (m - 1)
        (show m - 1 = m - 1 - ((0 : ℕ) : ℤ) by omega)
        (chernOperationsDMStacks Z hZ F' 1 hF' 1 m γ), hF1]
    exact hcast_cast (show m - 1 = m - 1 - ((0 : ℕ) : ℤ) by omega)
      (show m - 1 - ((0 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega)
      (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega)
      (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale F') m γ)
  rw [Fin.sum_univ_two]
  show chernOperationsDMStacks Z hZ E' 1 hE' 1 m γ =
    cast (congrArg (rationalChowGroup Z.X)
        (show m - ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega))
      (firstChernChowOperationIter Z hZ L' 1 (m - ((0 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ F' 1 hF' 0 m γ)) +
    cast (congrArg (rationalChowGroup Z.X)
        (show m - (1 : ℤ) - ((0 : ℕ) : ℤ) = m - ((1 : ℕ) : ℤ) by push_cast; omega))
      (firstChernChowOperationIter Z hZ L' 0 (m - 1)
        (chernOperationsDMStacks Z hZ F' 1 hF' 1 m γ))
  rw [hterm0, hterm1,
    ← hcast_add (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega),
    add_comm (firstChernChowOperation Z hZ L' m γ)
      (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale F') m γ),
    ← hadd, ← hisoE, ← hE1]
  show cast (congrArg (rationalChowGroup Z.X)
        (show m - ((1 : ℕ) : ℤ) = m - 1 by push_cast; omega))
      (chernOperationsDMStacks Z hZ E' 1 hE' 1 m γ) =
    cast (congrArg (rationalChowGroup Z.X)
        (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega))
      (chernOperationsDMStacks Z hZ E' 1 hE' 1 m γ)
  exact hcast_eq (show m - ((1 : ℕ) : ℤ) = m - 1 by push_cast; omega)
    (show m - 1 = m - ((1 : ℕ) : ℤ) by push_cast; omega) _


private theorem twistCast_cast {Z : StackInGroupoids.{u}} {a b c : ℤ}
    (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (x : rationalChowGroup Z a) :
    cast (congrArg (rationalChowGroup Z) h₂) (cast (congrArg (rationalChowGroup Z) h₁) x) =
      cast (congrArg (rationalChowGroup Z) h₃) x := by
  cases h₁; cases h₂; rfl

private theorem twistCast_zero {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b) :
    cast (congrArg (rationalChowGroup Z) h) (0 : rationalChowGroup Z a) = 0 := by
  cases h; rfl

private theorem twistCast_add {Z : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
    (x y : rationalChowGroup Z a) :
    cast (congrArg (rationalChowGroup Z) h) (x + y) =
      cast (congrArg (rationalChowGroup Z) h) x + cast (congrArg (rationalChowGroup Z) h) y := by
  cases h; rfl

private theorem twistCast_sum {Z : StackInGroupoids.{u}} {ι : Type*} {a b : ℤ} (h : a = b)
    (s : Finset ι) (f : ι → rationalChowGroup Z a) :
    cast (congrArg (rationalChowGroup Z) h) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cast (congrArg (rationalChowGroup Z) h) (f i) := by
  cases h; rfl

private theorem twistIter_idx {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (t : ℤ) (z : rationalChowGroup Z.X t) :
    firstChernChowOperationIter Z hZ M n₂ t z =
      cast (congrArg (rationalChowGroup Z.X) (congrArg (fun n : ℕ => t - (n : ℤ)) h))
        (firstChernChowOperationIter Z hZ M n₁ t z) := by
  cases h; rfl

/-- Abstract inductive step algebra: given a short exact sequence `0 → A → pF → Q → 0` of
ranks `(1, k+2, k+1)` and a twisted sequence `0 → At → pE → Qt → 0`, plus the induction
hypothesis for `Q` twisted by `Lp`, the top Chern operation of `pE` equals the twisted sum
for `pF`. All stack objects are opaque parameters so Lean never unfolds projective bundles. -/
private theorem twistCoreAlgAux {K : Type u} [Field K] {k : ℕ}
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (A Q pF pE At Qt : StackFiniteLocallyFreeModule P.X)
    (hA : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hQ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (Q.pullback x).rank t = k + 1)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (pF.pullback x).rank t = k + 1 + 1)
    (hpE : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (pE.pullback x).rank t = k + 1 + 1)
    (hAt : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (At.pullback x).rank t = 1)
    (hQt : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (Qt.pullback x).rank t = k + 1)
    (f : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale pF)
    (g : stackFiniteLocallyFree_toEtale pF ⟶ stackFiniteLocallyFree_toEtale Q)
    (w : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g w).ShortExact)
    (f' : stackFiniteLocallyFree_toEtale At ⟶ stackFiniteLocallyFree_toEtale pE)
    (g' : stackFiniteLocallyFree_toEtale pE ⟶ stackFiniteLocallyFree_toEtale Qt)
    (w' : f' ≫ g' = 0)
    (hseq' : (ShortComplex.mk f' g' w').ShortExact)
    (Lp : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) Lp]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale A)]
    (α : stackFiniteLocallyFree_toEtale At ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale A))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp)))
    (d : ℤ) (δ : rationalChowGroup P.X d)
    (hIH : chernOperationsDMStacks P hP Qt (k + 1) hQt (k + 1) d δ =
      ∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) = d - ((k + 1 : ℕ) : ℤ) by
            have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) :
    chernOperationsDMStacks P hP pE (k + 1 + 1) hpE (k + 1 + 1) d δ =
      ∑ i : Fin (k + 1 + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show d - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) = d - ((k + 1 + 1 : ℕ) : ℤ) by
            have hi := i.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - i.val) (d - (i.val : ℤ))
          (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF i.val d δ)) := by
  have hlineA := (chernOperationsPart3ELineBundleFormula P hP (stackFiniteLocallyFree_toEtale A)).2 A hA ⟨Iso.refl _⟩
  haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      (R := structureSheaf P.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale A))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp))) := by
    haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
          (stackFiniteLocallyFree_toEtale A)) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison P.X).hom _
    haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison P.X).hom _
    haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale A))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp)) :=
      TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing P.X.toSchPseudofunctor)
        (M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
          (stackFiniteLocallyFree_toEtale A))
        (N := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp)
    exact isInvertible_restrictScalars_of_isIso (structureSheafComparison P.X).inv _
  have hlineAt := (chernOperationsPart3ELineBundleFormula P hP
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
      (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
          (stackFiniteLocallyFree_toEtale A))
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp)))).2
    At hAt ⟨α⟩
  have hisoAt : ∀ t z,
      firstChernChowOperation P hP
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
          (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj
              (stackFiniteLocallyFree_toEtale A))
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).hom).obj Lp))) t z =
      (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) t +
        firstChernChowOperation P hP Lp t) z :=
    fun t z => LinearMap.congr_fun
      (firstChernChowOperation_tensor_additivity P hP (stackFiniteLocallyFree_toEtale A) Lp t) z
  -- Step 1: c_kk(pF) = c_kk(Q) + c_1(A) c_{kk-1}(Q) for kk ≥ 1
  have hpFtop : ∀ (kk : ℕ) (hkk : 1 ≤ kk),
      chernOperationsDMStacks P hP pF (k + 1 + 1) hpF kk d δ =
        chernOperationsDMStacks P hP Q (k + 1) hQ kk d δ +
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((kk - 1 : ℕ) : ℤ) - 1 = d - (kk : ℤ) by omega))
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A)
            (d - ((kk - 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (kk - 1) d δ)) := by
    intro kk hkk
    rw [twistWhitneyPointAux P hP A pF Q 1 (k + 1 + 1) (k + 1) hA hpF hQ f g w hseq kk d δ]
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (kk + 1))),
        i ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (kk + 1))) →
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((kk - i.val : ℕ) : ℤ) - (i.val : ℤ) = d - (kk : ℤ) by
              have hi := i.isLt; omega))
          (chernOperationsDMStacks P hP A 1 hA i.val (d - ((kk - i.val : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (kk - i.val) d δ)) = 0 := by
      intro i _ hi
      have hgt : 1 < i.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
        omega
      rw [(hlineA _ _).2 i.val hgt]
      exact twistCast_zero (by have hi := i.isLt; omega)
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub]
    have hne : (⟨0, by omega⟩ : Fin (kk + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_pair hne]
    congr 1
    · have hf0 := chernOperationsPart3AZeroIdentity P hP A 1 hA (d - (kk : ℤ))
        (chernOperationsDMStacks P hP Q (k + 1) hQ kk d δ)
      simpa using hf0
    · rw [(hlineA _ _).1]
  -- Step 2: c_{k+2}(pE) = (c_1(A) + c_1(Lp)) c_{k+1}(Qt)
  have hpEtop :
      chernOperationsDMStacks P hP pE (k + 1 + 1) hpE (k + 1 + 1) d δ =
      cast (congrArg (rationalChowGroup P.X)
          (show d - ((k + 1 : ℕ) : ℤ) - 1 = d - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
        ((firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - ((k + 1 : ℕ) : ℤ)) +
          firstChernChowOperation P hP Lp (d - ((k + 1 : ℕ) : ℤ)))
          (chernOperationsDMStacks P hP Qt (k + 1) hQt (k + 1) d δ)) := by
    rw [twistWhitneyPointAux P hP At pE Qt 1 (k + 1 + 1) (k + 1) hAt hpE hQt f' g' w' hseq'
      (k + 1 + 1) d δ]
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1 + 1 + 1))),
        i ∉ ({⟨1, by omega⟩} : Finset (Fin (k + 1 + 1 + 1))) →
        cast (congrArg (rationalChowGroup P.X)
            (show d - (((k + 1 + 1) - i.val : ℕ) : ℤ) - (i.val : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
          (chernOperationsDMStacks P hP At 1 hAt i.val (d - (((k + 1 + 1) - i.val : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Qt (k + 1) hQt ((k + 1 + 1) - i.val) d δ)) = 0 := by
      intro i _ hi
      have hi1 : i.val ≠ 1 := by simpa [Finset.mem_singleton, Fin.ext_iff] using hi
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        show cast (congrArg (rationalChowGroup P.X)
              (show d - ((k + 1 + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) =
                d - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
            (chernOperationsDMStacks P hP At 1 hAt 0 (d - ((k + 1 + 1 : ℕ) : ℤ))
              (chernOperationsDMStacks P hP Qt (k + 1) hQt (k + 1 + 1) d δ)) = 0
        rw [chernOperationRankBound P hP Qt (k + 1) hQt (k + 1 + 1) (by omega) d δ, map_zero]
        exact twistCast_zero (by push_cast; omega)
      · rw [(hlineAt _ _).2 i.val (by omega)]
        exact twistCast_zero (by have hi := i.isLt; omega)
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_singleton]
    show cast (congrArg (rationalChowGroup P.X)
          (show d - ((k + 1 : ℕ) : ℤ) - 1 = d - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
        (chernOperationsDMStacks P hP At 1 hAt 1 (d - ((k + 1 : ℕ) : ℤ))
          (chernOperationsDMStacks P hP Qt (k + 1) hQt (k + 1) d δ)) = _
    rw [(hlineAt _ _).1, hisoAt]
  -- Step 3: expand LHS via hpEtop + hIH + commutativity
  have htermX : ∀ j : Fin (k + 1 + 1),
      cast (congrArg (rationalChowGroup P.X)
          (show d - ((k + 1 : ℕ) : ℤ) - 1 = d - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
        ((firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - ((k + 1 : ℕ) : ℤ)) +
            firstChernChowOperation P hP Lp (d - ((k + 1 : ℕ) : ℤ)))
          (cast (congrArg (rationalChowGroup P.X)
              (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) =
                d - ((k + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
            (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) (d - (j.val : ℤ))
              (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)))) =
      cast (congrArg (rationalChowGroup P.X)
          (show ((d - (j.val : ℤ)) - 1) - (((k + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) ((d - (j.val : ℤ)) - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - (j.val : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) +
      cast (congrArg (rationalChowGroup P.X)
          (show d - (j.val : ℤ) - (((k + 1 + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - j.val) (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)) := by
    intro j
    have hj := j.isLt
    rw [LinearMap.add_apply, twistCast_add]
    · congr 1
      · have hh : d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) = d - ((k + 1 : ℕ) : ℤ) := by omega
        have h1 := fun (y : rationalChowGroup P.X (d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ))) =>
          (congrArg ((firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A)) _) (Stacks.SheafOfModules.gradedCast_eq_of_heq
              (Y := rationalChowGroup P.X) hh
              (cast_heq (congrArg (rationalChowGroup P.X) hh) y).symm).symm).trans
            ((Stacks.SheafOfModules.gradedCast_dependent (Y := rationalChowGroup P.X)
              (Z := fun t => rationalChowGroup P.X ((fun t : ℤ => t - 1) t)) (fun t => (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A)) t) hh y).trans
              (Stacks.SheafOfModules.gradedCast_eq_of_heq
                (Y := fun t => rationalChowGroup P.X ((fun t : ℤ => t - 1) t)) hh
                (cast_heq (congrArg (rationalChowGroup P.X) (congrArg (fun t : ℤ => t - 1) hh)) ((firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A)) _ y)).symm))
        rw [h1, twistCast_cast _ _ (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) - 1 =
            d - ((k + 1 + 1 : ℕ) : ℤ) by omega)]
        have hc := twistCommIterAux hP (stackFiniteLocallyFree_toEtale A) Lp
          ((k + 1) - j.val) (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)
        have hc' := congrArg (cast (congrArg (rationalChowGroup P.X)
          (show ((d - (j.val : ℤ)) - 1) - (((k + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by omega))) hc
        rw [twistCast_cast (h₃ := show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) - 1 =
          d - ((k + 1 + 1 : ℕ) : ℤ) by omega)] at hc'
        exact hc'
        all_goals push_cast; omega
      · have hh : d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) = d - ((k + 1 : ℕ) : ℤ) := by omega
        have h1 := fun (y : rationalChowGroup P.X (d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ))) =>
          (congrArg ((firstChernChowOperation P hP Lp) _) (Stacks.SheafOfModules.gradedCast_eq_of_heq
              (Y := rationalChowGroup P.X) hh
              (cast_heq (congrArg (rationalChowGroup P.X) hh) y).symm).symm).trans
            ((Stacks.SheafOfModules.gradedCast_dependent (Y := rationalChowGroup P.X)
              (Z := fun t => rationalChowGroup P.X ((fun t : ℤ => t - 1) t)) (fun t => (firstChernChowOperation P hP Lp) t) hh y).trans
              (Stacks.SheafOfModules.gradedCast_eq_of_heq
                (Y := fun t => rationalChowGroup P.X ((fun t : ℤ => t - 1) t)) hh
                (cast_heq (congrArg (rationalChowGroup P.X) (congrArg (fun t : ℤ => t - 1) hh)) ((firstChernChowOperation P hP Lp) _ y)).symm))
        rw [h1, twistCast_cast _ _ (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) - 1 =
            d - ((k + 1 + 1 : ℕ) : ℤ) by omega)]
        have hs : ((k + 1) - j.val) + 1 = (k + 1 + 1) - j.val := by omega
        have hstep := firstChernChowOperationIter_succ _ hP Lp ((k + 1) - j.val) (d - (j.val : ℤ))
          (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) - 1 =
            d - (j.val : ℤ) - ((((k + 1) - j.val) + 1 : ℕ) : ℤ) by push_cast; omega)
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)
        have hidx := twistIter_idx hP Lp hs (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)
        rw [hidx, twistCast_cast _ _ (show d - (j.val : ℤ) - ((((k + 1) - j.val) + 1 : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by omega), hstep,
          twistCast_cast _ _ (show d - (j.val : ℤ) - (((k + 1) - j.val : ℕ) : ℤ) - 1 =
            d - ((k + 1 + 1 : ℕ) : ℤ) by omega)]
        all_goals push_cast; omega
    all_goals push_cast; omega
  have hLHS :
      chernOperationsDMStacks P hP pE (k + 1 + 1) hpE (k + 1 + 1) d δ =
      (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show ((d - (j.val : ℤ)) - 1) - (((k + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) ((d - (j.val : ℤ)) - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - (j.val : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)))) +
      (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show d - (j.val : ℤ) - (((k + 1 + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - j.val) (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) := by
    rw [hpEtop, hIH, map_sum, twistCast_sum, Finset.sum_congr rfl (fun j _ => htermX j),
      Finset.sum_add_distrib]
    push_cast; omega
  -- Step 4: expand RHS via hpFtop, c_0 = id, c_{k+2}(Q) = 0
  have hRHS :
      (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show ((d - (j.val : ℕ)) - 1) - (((k + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) ((d - (j.val : ℤ)) - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - (j.val : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ)))) +
      (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show d - (j.val : ℤ) - (((k + 1 + 1) - j.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - j.val) (d - (j.val : ℤ))
          (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) =
      ∑ i : Fin (k + 1 + 1 + 1), cast (congrArg (rationalChowGroup P.X)
          (show d - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
        (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - i.val) (d - (i.val : ℤ))
          (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF i.val d δ)) := by
    have htermR : ∀ j : Fin (k + 1 + 1),
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((j.val + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))
            (d - ((j.val + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF (j.val + 1) d δ)) =
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((j.val + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))
            (d - ((j.val + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (j.val + 1) d δ)) +
        cast (congrArg (rationalChowGroup P.X)
            (show ((d - (j.val : ℤ)) - 1) - (((k + 1) - j.val : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1) - j.val) ((d - (j.val : ℤ)) - 1)
            (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - (j.val : ℤ))
              (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) := by
      intro j
      have hj := j.isLt
      rw [hpFtop (j.val + 1) (by omega), map_add, twistCast_add (h := by omega)]
      congr 1
      have hsub : (j.val + 1) - 1 = j.val := Nat.add_sub_cancel j.val 1
      have hsub2 : (k + 1 + 1) - (j.val + 1) = (k + 1) - j.val := by omega
      have hh : d - ((j.val + 1 - 1 : ℕ) : ℤ) - 1 = d - ((j.val + 1 : ℕ) : ℤ) := by omega
      have h1 := fun (y : rationalChowGroup P.X (d - ((j.val + 1 - 1 : ℕ) : ℤ) - 1)) =>
        (congrArg ((firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))) _) (Stacks.SheafOfModules.gradedCast_eq_of_heq
            (Y := rationalChowGroup P.X) hh
            (cast_heq (congrArg (rationalChowGroup P.X) hh) y).symm).symm).trans
          ((Stacks.SheafOfModules.gradedCast_dependent (Y := rationalChowGroup P.X)
            (Z := fun t => rationalChowGroup P.X ((fun t : ℤ => t - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ)) t)) (fun t => (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))) t) hh y).trans
            (Stacks.SheafOfModules.gradedCast_eq_of_heq
              (Y := fun t => rationalChowGroup P.X ((fun t : ℤ => t - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ)) t)) hh
              (cast_heq (congrArg (rationalChowGroup P.X) (congrArg (fun t : ℤ => t - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ)) hh)) ((firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))) _ y)).symm))
      rw [h1]
      rw [twistCast_cast (h₁ := by omega) (h₂ := by omega) (h₃ := by omega)]
      have hEq :
          ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
            (h₁ : (d - (a₁ : ℤ) - 1) - (b₁ : ℤ) = d - ((k + 1 + 1 : ℕ) : ℤ))
            (h₂ : ((d - (a₂ : ℤ)) - 1) - (b₂ : ℤ) = d - ((k + 1 + 1 : ℕ) : ℤ)),
          cast (congrArg (rationalChowGroup P.X) h₁)
            (firstChernChowOperationIter P hP Lp b₁ (d - (a₁ : ℤ) - 1)
              (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A)
                (d - (a₁ : ℤ))
                (chernOperationsDMStacks P hP Q (k + 1) hQ a₁ d δ))) =
          cast (congrArg (rationalChowGroup P.X) h₂)
            (firstChernChowOperationIter P hP Lp b₂ ((d - (a₂ : ℤ)) - 1)
              (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) (d - (a₂ : ℤ))
                (chernOperationsDMStacks P hP Q (k + 1) hQ a₂ d δ))) := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      exact hEq _ _ _ _ hsub hsub2 (by omega) (by omega)
    have hterm0 :
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ)) =
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ)) := by
      have hp0 : chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ =
          chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ := by
        have h1 := chernOperationsPart3AZeroIdentity P hP pF (k + 1 + 1) hpF d δ
        have h2 := chernOperationsPart3AZeroIdentity P hP Q (k + 1) hQ d δ
        simpa using h1.trans h2.symm
      rw [hp0]
    have hlast :
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((k + 1 + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (k + 1 + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (k + 1 + 1))
            (d - ((k + 1 + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (k + 1 + 1) d δ)) = 0 := by
      rw [chernOperationRankBound P hP Q (k + 1) hQ (k + 1 + 1) (by omega) d δ, map_zero,
        twistCast_zero]
      simp
    have hp0 : chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ =
        chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ := by
      have h1 := chernOperationsPart3AZeroIdentity P hP pF (k + 1 + 1) hpF d δ
      have h2 := chernOperationsPart3AZeroIdentity P hP Q (k + 1) hQ d δ
      simpa using h1.trans h2.symm
    symm
    rw [Fin.sum_univ_succ]
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [Finset.sum_congr rfl (fun j _ => htermR j), Finset.sum_add_distrib]
    have hterm0eq :
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ)) =
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ)) := by
      exact hp0 ▸ rfl
    have hsplitQ :
        (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
            (show d - (j.val : ℤ) - (((k + 1 + 1) - j.val : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - j.val) (d - (j.val : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ j.val d δ))) =
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ)) +
        (∑ j : Fin (k + 1), cast (congrArg (rationalChowGroup P.X)
            (show d - ((j.val + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))
            (d - ((j.val + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (j.val + 1) d δ))) := by
      rw [Fin.sum_univ_succ]; rfl
    have hsplitQ' :
        (∑ j : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup P.X)
            (show d - ((j.val + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))
            (d - ((j.val + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (j.val + 1) d δ))) =
        (∑ j : Fin (k + 1), cast (congrArg (rationalChowGroup P.X)
            (show d - ((j.val + 1 : ℕ) : ℤ) - (((k + 1 + 1) - (j.val + 1) : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by have hj := j.isLt; omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - (j.val + 1))
            (d - ((j.val + 1 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ (j.val + 1) d δ))) + 0 := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hlast]
    rw [hsplitQ, hsplitQ']
    have h0eq : ∀ (ha : d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
          d - ((k + 1 + 1 : ℕ) : ℤ)),
        cast (congrArg (rationalChowGroup P.X) ha)
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ)) =
        cast (congrArg (rationalChowGroup P.X) ha)
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ)) := by
      intro ha; rw [hp0]
    have h0 :
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF 0 d δ)) =
        cast (congrArg (rationalChowGroup P.X)
            (show d - ((0 : ℕ) : ℤ) - (((k + 1 + 1) - 0 : ℕ) : ℤ) =
              d - ((k + 1 + 1 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter P hP Lp ((k + 1 + 1) - 0) (d - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks P hP Q (k + 1) hQ 0 d δ)) := h0eq (by omega)
    conv_lhs => arg 1; exact h0
    abel
  exact hLHS.trans hRHS

/-- Opaque helper for comparing one pulled-back summand of the twisted top Chern formula. -/
private theorem twistPullSumTermAux {K : Type u} [Field K] {k : ℕ}
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Z)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left (k + 1))
    (F' : StackFiniteLocallyFreeModule Z.X)
    (hF' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = k + 1 + 1)
    (pF : StackFiniteLocallyFreeModule P.X)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = k + 1 + 1)
    (L' : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L']
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hP.1 hZ.1 L')]
    (m : ℤ) (γ : rationalChowGroup Z.X m) (i : Fin (k + 1 + 1 + 1))
    (hDF : cast (congrArg (rationalChowGroup P.X)
          (show (m - (i.val : ℤ)) + ((k + 1 : ℕ) : ℤ) =
            (m + ((k + 1 : ℕ) : ℤ)) - (i.val : ℤ) by omega))
        (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - (i.val : ℤ))
          (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ)) =
        chernOperationsDMStacks P hP pF (k + 1 + 1) hpF i.val (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ)) :
    let d : ℤ := m + ((k + 1 : ℕ) : ℤ)
    let δ : rationalChowGroup P.X d := rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ
    cast (congrArg (rationalChowGroup P.X)
        (show d - ((k + 1 + 1 : ℕ) : ℤ) =
          (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by dsimp only [d]; push_cast; omega))
      (cast (congrArg (rationalChowGroup P.X)
          (show d - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
            d - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
        (firstChernChowOperationIter P hP (rationalSectionPullbackTarget p.left hP.1 hZ.1 L')
          ((k + 1 + 1) - i.val) (d - (i.val : ℤ))
          (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF i.val d δ))) =
    rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
      (cast (congrArg (rationalChowGroup Z.X)
          (show m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
            m - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
        (firstChernChowOperationIter Z hZ L' ((k + 1 + 1) - i.val) (m - (i.val : ℤ))
          (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ))) := by
  intro d δ
  have hi := i.isLt
  have hiter := firstChernIterFlatPullback Z hZ P hP p hpFlat (k + 1) hpDim L'
    ((k + 1 + 1) - i.val) (m - (i.val : ℤ))
    (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ)
  have hh1 : (m - (i.val : ℤ)) + ((k + 1 : ℕ) : ℤ) = d - (i.val : ℤ) := by dsimp only [d]; omega
  have hmap := ((fun (y : rationalChowGroup P.X ((m - (i.val : ℤ)) + ((k + 1 : ℕ) : ℤ))) =>
    (congrArg ((firstChernChowOperationIter P hP (rationalSectionPullbackTarget p.left hP.1 hZ.1 L') ((k + 1 + 1) - i.val)) _) (Stacks.SheafOfModules.gradedCast_eq_of_heq
        (Y := rationalChowGroup P.X) hh1
        (cast_heq (congrArg (rationalChowGroup P.X) hh1) y).symm).symm).trans
      ((Stacks.SheafOfModules.gradedCast_dependent (Y := rationalChowGroup P.X)
        (Z := fun t => rationalChowGroup P.X ((fun t : ℤ => t - (((k + 1 + 1) - i.val : ℕ) : ℤ)) t)) (fun t => (firstChernChowOperationIter P hP (rationalSectionPullbackTarget p.left hP.1 hZ.1 L') ((k + 1 + 1) - i.val)) t) hh1 y).trans
        (Stacks.SheafOfModules.gradedCast_eq_of_heq
          (Y := fun t => rationalChowGroup P.X ((fun t : ℤ => t - (((k + 1 + 1) - i.val : ℕ) : ℤ)) t)) hh1
          (cast_heq (congrArg (rationalChowGroup P.X) (congrArg (fun t : ℤ => t - (((k + 1 + 1) - i.val : ℕ) : ℤ)) hh1)) ((firstChernChowOperationIter P hP (rationalSectionPullbackTarget p.left hP.1 hZ.1 L') ((k + 1 + 1) - i.val)) _ y)).symm))) (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - (i.val : ℤ))
      (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ)))
  have hh2 : m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
      m - ((k + 1 + 1 : ℕ) : ℤ) := by omega
  have hpull := ((fun (y : rationalChowGroup Z.X (m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ))) =>
    (congrArg ((rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim) _) (Stacks.SheafOfModules.gradedCast_eq_of_heq
        (Y := rationalChowGroup Z.X) hh2
        (cast_heq (congrArg (rationalChowGroup Z.X) hh2) y).symm).symm).trans
      ((Stacks.SheafOfModules.gradedCast_dependent (Y := rationalChowGroup Z.X)
        (Z := fun t => rationalChowGroup P.X ((fun t : ℤ => t + ((k + 1 : ℕ) : ℤ)) t)) (fun t => (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim) t) hh2 y).trans
        (Stacks.SheafOfModules.gradedCast_eq_of_heq
          (Y := fun t => rationalChowGroup P.X ((fun t : ℤ => t + ((k + 1 : ℕ) : ℤ)) t)) hh2
          (cast_heq (congrArg (rationalChowGroup P.X) (congrArg (fun t : ℤ => t + ((k + 1 : ℕ) : ℤ)) hh2)) ((rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim) _ y)).symm))) (firstChernChowOperationIter Z hZ L' ((k + 1 + 1) - i.val) (m - (i.val : ℤ))
      (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ)))
  rw [twistCast_cast _ _ (show d - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
      (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by dsimp only [d]; omega)]
  rw [← hDF, hmap, twistCast_cast _ _ (show (m - (i.val : ℤ)) + ((k + 1 : ℕ) : ℤ) -
      (((k + 1 + 1) - i.val : ℕ) : ℤ) = (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by omega)]
  rw [hpull]
  have hc := congrArg (cast (congrArg (rationalChowGroup P.X)
    (show (m - (i.val : ℤ) + ((k + 1 : ℕ) : ℤ)) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
      (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by omega))) hiter
  rw [twistCast_cast _ _ (show (m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ)) +
      ((k + 1 : ℕ) : ℤ) = (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by omega)] at hc
  exact hc.symm
  all_goals try dsimp only [d]
  all_goals push_cast; omega

/-- Opaque helper for assembling the pulled-back sum equality of the twisted top Chern formula. -/
private theorem twistPullSumEqAux {K : Type u} [Field K] {k : ℕ}
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Z)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left (k + 1))
    (F' E' : StackFiniteLocallyFreeModule Z.X)
    (hF' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = k + 1 + 1)
    (hE' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = k + 1 + 1)
    (pF pE : StackFiniteLocallyFreeModule P.X)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = k + 1 + 1)
    (hpE : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pE.pullback x).rank t = k + 1 + 1)
    (L' : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L']
    (Lp : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [hLp : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) Lp]
    (hLpEq : Lp = rationalSectionPullbackTarget p.left hP.1 hZ.1 L')
    (m : ℤ) (γ : rationalChowGroup Z.X m)
    (hDEE : cast (congrArg (rationalChowGroup P.X)
          (show (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) =
            (m + ((k + 1 : ℕ) : ℤ)) - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
        (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
          (chernOperationsDMStacks Z hZ E' (k + 1 + 1) hE' (k + 1 + 1) m γ)) =
        chernOperationsDMStacks P hP pE (k + 1 + 1) hpE (k + 1 + 1) (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ))
    (hDF : ∀ j : ℕ, cast (congrArg (rationalChowGroup P.X)
          (show (m - (j : ℤ)) + ((k + 1 : ℕ) : ℤ) =
            (m + ((k + 1 : ℕ) : ℤ)) - (j : ℤ) by omega))
        (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - (j : ℤ))
          (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' j m γ)) =
        chernOperationsDMStacks P hP pF (k + 1 + 1) hpF j (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ))
    (hCore : chernOperationsDMStacks P hP pE (k + 1 + 1) hpE (k + 1 + 1) (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ) =
        ∑ i : Fin (k + 1 + 1 + 1), cast (congrArg (rationalChowGroup P.X)
            (show (m + ((k + 1 : ℕ) : ℤ)) - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
              (m + ((k + 1 : ℕ) : ℤ)) - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
          (firstChernChowOperationIter P hP Lp
            ((k + 1 + 1) - i.val) ((m + ((k + 1 : ℕ) : ℤ)) - (i.val : ℤ))
            (chernOperationsDMStacks P hP pF (k + 1 + 1) hpF i.val (m + ((k + 1 : ℕ) : ℤ))
              (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ)))) :
    rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ E' (k + 1 + 1) hE' (k + 1 + 1) m γ) =
      rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
        (∑ i : Fin (k + 1 + 1 + 1), cast (congrArg (rationalChowGroup Z.X)
            (show m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
              m - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
          (firstChernChowOperationIter Z hZ L' ((k + 1 + 1) - i.val) (m - (i.val : ℤ))
            (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ))) := by
  subst hLpEq
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hP.1 hZ.1 L') := hLp
  have hL := (eq_cast_iff_heq (e := congrArg (rationalChowGroup P.X)
    (show (m + ((k + 1 : ℕ) : ℤ)) - ((k + 1 + 1 : ℕ) : ℤ) =
      (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) by push_cast; omega))).mpr
    (cast_eq_iff_heq.mp hDEE)
  rw [hL, hCore, twistCast_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    twistPullSumTermAux Z hZ P hP p hpFlat hpDim F' hF' pF hpF L' m γ i (hDF i.val))
  all_goals push_cast; omega

private theorem twistProjInjAux {K : Type u} [Field K] {k : ℕ}
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (F' : StackFiniteLocallyFreeModule Z.X)
    (hF' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = k + 1 + 1)
    (dd : ℤ) (x : rationalChowGroup Z.X dd)
    (hx :
      let hFet := stackFiniteLocallyFree_toEtale_hasRank hZ.1 F' (k + 1 + 1) hF'
      let P := stackProjectiveBundleStack Z hZ.1 (stackFiniteLocallyFree_toEtale F') hFet
      let p := stackProjectiveBundleProj Z hZ.1 (stackFiniteLocallyFree_toEtale F') hFet
      let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hZ.1 _ hFet,
          HodgeAtoms.stackProjectiveBundle_isSeparated hZ.1 hZ.2.1 _ hFet,
          stackProjectiveBundle_isFiniteType hZ.1 hZ.2.2 _ hFet⟩
      rationalChowFlatPullback hP hZ p (stackProjectiveBundle_isFlat hZ.1 _ hFet) (k + 1)
        (stackProjectiveBundle_isPureRelativeDimension hZ.1 _ (Nat.succ_pos (k + 1)) hFet)
        dd x = 0) :
    x = 0 := by
  have hSY := projectiveBundlePullbackSY Z hZ F' (k + 1) hF' dd (k + 1) x
  have htop : ∀ (s : ℕ) (hs : s = k + 1)
      (hh : dd + ((k + 1 + 1 : ℕ) : ℤ) - 1 - (s : ℤ) = dd),
      cast (congrArg (rationalChowGroup Z.X) hh)
        ((segreOperationsDMStacks Z hZ F' (k + 1 + 1) hF').1 s dd x) = x →
      x = 0 := by
    intro s hs hh ht
    subst hs
    rw [← ht, hSY, hx]
    simp only [map_zero]
    rw [twistCast_zero, twistCast_zero]
    all_goals push_cast; omega
  exact htop (k + 1 + 1 - 1) (Nat.add_sub_cancel _ _) (by push_cast; omega)
    (segreTopIdentity_succ Z hZ F' (k + 1) hF' dd x)

private theorem twistRealizeTensorAux
    (P : StackInGroupoids.{u}) (hP : IsDeligneMumford P)
    (Lp : SheafOfModules.{u + 1} (structureSheaf P.toSchPseudofunctor))
    (MLp : StackFiniteLocallyFreeModule P)
    (hMLp : ∀ (x : P.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (MLp.pullback x).rank t = 1)
    (eMLp : stackFiniteLocallyFree_toEtale MLp ≅ Lp)
    (G : StackFiniteLocallyFreeModule P) (g : ℕ)
    (hG : ∀ (x : P.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = g) :
    (∀ (x : P.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor G MLp).pullback x).rank t = g) ∧
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor G MLp) ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing P.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale G))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P).hom).obj Lp))) := by
  refine ⟨fun x t => ?_, ?_⟩
  · change ((G.pullback x) ⊗ (MLp.pullback x)).rank t = g
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hG x t, hMLp x t, mul_one]
  · obtain ⟨e0⟩ := stackFiniteLocallyFree_toEtale_tensor hP G MLp
    exact ⟨e0 ≪≫ (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison P).inv).mapIso
      (TauCeti.SheafOfModules.tensorProductCongrRight
        (structureSheafCommRing P.toSchPseudofunctor)
        (M := (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison P).hom).obj (stackFiniteLocallyFree_toEtale G))
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison P).hom).mapIso eMLp))⟩

private theorem twistSuccApplyAux {K : Type u} [Field K] {k : ℕ}
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Z)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left (k + 1))
    (F' E' : StackFiniteLocallyFreeModule Z.X)
    (hF' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = k + 1 + 1)
    (hE' : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = k + 1 + 1)
    (L' : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L']
    (he : Nonempty (stackFiniteLocallyFree_toEtale E' ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Z.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj
            (stackFiniteLocallyFree_toEtale F'))
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj L'))))
    (Aline Q : StackFiniteLocallyFreeModule P.X)
    (hAline : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Aline.pullback x).rank t = 1)
    (hQ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Q.pullback x).rank t = k + 1)
    (f : stackFiniteLocallyFree_toEtale Aline ⟶
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F'))
    (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F') ⟶
      stackFiniteLocallyFree_toEtale Q)
    (w : f ≫ g = @Zero.zero _
      (@CategoryTheory.Limits.HasZeroMorphisms.zero
        (SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
        _
        (@CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
          (SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
          _
          (SheafOfModules.instPreadditive (structureSheaf P.X.toSchPseudofunctor)))
        _ _))
    (hseq : (ShortComplex.mk f g w).ShortExact)
    (ih : ∀ (Z' : StackOver (Spec (CommRingCat.of K)))
      (hZ' : IsDeligneMumford Z'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z')
      (F'' : StackFiniteLocallyFreeModule Z'.X)
      (hF'' : ∀ (x : Z'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F''.pullback x).rank t = k + 1)
      (L'' : SheafOfModules.{u + 1} (structureSheaf Z'.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z'.X.toSchPseudofunctor) L'']
      (E'' : StackFiniteLocallyFreeModule Z'.X)
      (hE'' : ∀ (x : Z'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E''.pullback x).rank t = k + 1),
      Nonempty (stackFiniteLocallyFree_toEtale E'' ≅
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z'.X).inv).obj
          (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Z'.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z'.X).hom).obj
              (stackFiniteLocallyFree_toEtale F''))
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z'.X).hom).obj L''))) →
      ∀ (m' : ℤ) (γ' : rationalChowGroup Z'.X m'),
        chernOperationsDMStacks Z' hZ' E'' (k + 1) hE'' (k + 1) m' γ' =
          ∑ i : Fin (k + 1 + 1), cast (congrArg (rationalChowGroup Z'.X)
              (show m' - (i.val : ℤ) - (((k + 1) - i.val : ℕ) : ℤ) = m' - ((k + 1 : ℕ) : ℤ) by
                have hi := i.isLt; omega))
            (firstChernChowOperationIter Z' hZ' L'' ((k + 1) - i.val) (m' - (i.val : ℤ))
              (chernOperationsDMStacks Z' hZ' F'' (k + 1) hF'' i.val m' γ')))
    (m : ℤ) (γ : rationalChowGroup Z.X m)
    (hDEE : cast (congrArg (rationalChowGroup P.X)
          (show (m - ((k + 1 + 1 : ℕ) : ℤ)) + ((k + 1 : ℕ) : ℤ) =
            (m + ((k + 1 : ℕ) : ℤ)) - ((k + 1 + 1 : ℕ) : ℤ) by push_cast; omega))
        (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
          (chernOperationsDMStacks Z hZ E' (k + 1 + 1) hE' (k + 1 + 1) m γ)) =
        chernOperationsDMStacks P hP (stackFiniteLocallyFree_pullback p.left E') (k + 1 + 1)
          (fun x t => hE' ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)
          (k + 1 + 1) (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ))
    (hDF : ∀ j : ℕ, cast (congrArg (rationalChowGroup P.X)
          (show (m - (j : ℤ)) + ((k + 1 : ℕ) : ℤ) =
            (m + ((k + 1 : ℕ) : ℤ)) - (j : ℤ) by omega))
        (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - (j : ℤ))
          (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' j m γ)) =
        chernOperationsDMStacks P hP (stackFiniteLocallyFree_pullback p.left F') (k + 1 + 1)
          (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)
          j (m + ((k + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ)) :
    rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
        (chernOperationsDMStacks Z hZ E' (k + 1 + 1) hE' (k + 1 + 1) m γ) =
      rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim (m - ((k + 1 + 1 : ℕ) : ℤ))
        (∑ i : Fin (k + 1 + 1 + 1), cast (congrArg (rationalChowGroup Z.X)
            (show m - (i.val : ℤ) - (((k + 1 + 1) - i.val : ℕ) : ℤ) =
              m - ((k + 1 + 1 : ℕ) : ℤ) by have hi := i.isLt; omega))
          (firstChernChowOperationIter Z hZ L' ((k + 1 + 1) - i.val) (m - (i.val : ℤ))
            (chernOperationsDMStacks Z hZ F' (k + 1 + 1) hF' i.val m γ))) := by
  haveI hAet : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale Aline) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 Aline 1 hAline)
  let Lp := rationalSectionPullbackTarget p.left hP.1 hZ.1 L'
  haveI hLp : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) Lp :=
    isInvertible_rationalSectionPullbackTarget p.left hP.1 hZ.1 L'
      (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Z.X.toSchPseudofunctor) L'))
  obtain ⟨MLp, hMLp, ⟨eMLp⟩⟩ := (chernOperationsPart3ELineBundleFormula P hP Lp).1
  obtain ⟨hAt, ⟨α⟩⟩ := twistRealizeTensorAux P.X hP.1 Lp MLp hMLp eMLp Aline 1 hAline
  obtain ⟨hQt, ⟨γiso⟩⟩ := twistRealizeTensorAux P.X hP.1 Lp MLp hMLp eMLp Q (k + 1) hQ
  obtain ⟨eE⟩ := he
  obtain ⟨β⟩ := twistTopChernPullComparison hP hZ p.left F' E' (k + 1 + 1) hF' hE' L' eE
  obtain ⟨f', g', w', hseq'⟩ := twistTopChernExact P f g w hseq Lp α β γiso
  let pF := stackFiniteLocallyFree_pullback p.left F'
  let pE := stackFiniteLocallyFree_pullback p.left E'
  have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = k + 1 + 1 :=
    fun x t => hF' ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
  have hpE : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pE.pullback x).rank t = k + 1 + 1 :=
    fun x t => hE' ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
  let d : ℤ := m + ((k + 1 : ℕ) : ℤ)
  let δ : rationalChowGroup P.X d := rationalChowFlatPullback hP hZ p hpFlat (k + 1) hpDim m γ
  have hIH := ih P hP Q hQ Lp (stackFiniteLocallyFree_tensor Q MLp) hQt ⟨γiso⟩ d δ
  have hCore := twistCoreAlgAux P hP Aline Q pF pE
    (stackFiniteLocallyFree_tensor Aline MLp) (stackFiniteLocallyFree_tensor Q MLp)
    hAline hQ hpF hpE hAt hQt f g w hseq f' g' w' hseq' Lp α d δ hIH
  have hL'inst : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.X.toSchPseudofunctor) L' := inferInstance
  exact @twistPullSumEqAux K _ k Z hZ P hP p hpFlat hpDim F' E' hF' hE'
    pF pE hpF hpE L' hL'inst Lp hLp rfl m γ hDEE hDF hCore

/-- The top Chern operation of a tensor product by a line bundle has the stated formula. -/
@[blueprint "qchern3_part3_f_twist_top_chern_formula"]
theorem chernOperationsPart3FTwistTopChernFormula
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L],
      let c := chernOperationsDMStacks Y hY F r hF
      (let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
        let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
        let FL := fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale F)) (toComm.obj L))
        (∃ E : StackFiniteLocallyFreeModule Y.X,
          HasRank E r ∧ Nonempty (stackFiniteLocallyFree_toEtale E ≅ FL)) ∧
        (∀ (E : StackFiniteLocallyFreeModule Y.X) (hE : HasRank E r),
          Nonempty (stackFiniteLocallyFree_toEtale E ≅ FL) →
          ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
            chernOperationsDMStacks Y hY E r hE r m γ =
              ∑ i : Fin (r + 1),
                cast (congrArg (rationalChowGroup Y.X)
                  (by omega : m - (i.val : ℤ) - ((r - i.val : ℕ) : ℤ) = m - (r : ℤ)))
                  (firstChernChowOperationIter Y hY L (r - i.val) (m - (i.val : ℤ))
                    (c i.val m γ)))) := by
  intro B Good HasRank Y hY F r hF L _ c toComm fromComm FL
  have key : ∀ (n : ℕ) (Z : StackOver B) (hZ : Good Z)
      (F' : StackFiniteLocallyFreeModule Z.X) (hF' : HasRank F' n)
      (L' : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L']
      (E' : StackFiniteLocallyFreeModule Z.X) (hE' : HasRank E' n),
      Nonempty (stackFiniteLocallyFree_toEtale E' ≅
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).inv).obj
          (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Z.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj
              (stackFiniteLocallyFree_toEtale F'))
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.X).hom).obj L'))) →
      ∀ (m : ℤ) (γ : rationalChowGroup Z.X m),
        chernOperationsDMStacks Z hZ E' n hE' n m γ =
          ∑ i : Fin (n + 1), cast (congrArg (rationalChowGroup Z.X)
              (show m - (i.val : ℤ) - ((n - i.val : ℕ) : ℤ) = m - (n : ℤ) by
                have hi := i.isLt; omega))
            (firstChernChowOperationIter Z hZ L' (n - i.val) (m - (i.val : ℤ))
              (chernOperationsDMStacks Z hZ F' n hF' i.val m γ)) := by
    intro n
    induction n with
    | zero =>
      intro Z hZ F' hF' L' _ E' hE' _ m γ
      rw [Fin.sum_univ_one]
      have h0E := chernOperationsPart3AZeroIdentity Z hZ E' 0 hE' m γ
      have h0F := chernOperationsPart3AZeroIdentity Z hZ F' 0 hF' m γ
      have hE'eq : chernOperationsDMStacks Z hZ E' 0 hE' 0 m γ =
          cast (congrArg (rationalChowGroup Z.X) (show m = m - ((0 : ℕ) : ℤ) by omega)) γ :=
        eq_cast_iff_heq.mpr (cast_eq_iff_heq.mp h0E)
      have hF'eq : chernOperationsDMStacks Z hZ F' 0 hF' 0 m γ =
          cast (congrArg (rationalChowGroup Z.X) (show m = m - ((0 : ℕ) : ℤ) by omega)) γ :=
        eq_cast_iff_heq.mpr (cast_eq_iff_heq.mp h0F)
      have hI0 := firstChernChowOperationIter_zero _ hZ L' (m - ((0 : ℕ) : ℤ))
        (show m - ((0 : ℕ) : ℤ) = (m - ((0 : ℕ) : ℤ)) - ((0 : ℕ) : ℤ) by omega)
        (chernOperationsDMStacks Z hZ F' 0 hF' 0 m γ)
      change chernOperationsDMStacks Z hZ E' 0 hE' 0 m γ =
        cast (congrArg (rationalChowGroup Z.X)
            (show m - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) by omega))
          (firstChernChowOperationIter Z hZ L' 0 (m - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks Z hZ F' 0 hF' 0 m γ))
      rw [hE'eq, hI0, twistCast_cast _ _ (show m - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) by omega),
        hF'eq, twistCast_cast]
      all_goals omega
    | succ k ih =>
      cases k with
      | zero =>
        intro Z hZ F' hF' L' _ E' hE' he m γ
        exact twistRankOneAux Z hZ F' hF' L' E' hE' he m γ
      | succ k =>
        intro Z hZ F' hF' L' _ E' hE' he m γ
        have hFet := stackFiniteLocallyFree_toEtale_hasRank hZ.1 F' (k + 1 + 1) hF'
        let P := stackProjectiveBundleStack Z hZ.1 (stackFiniteLocallyFree_toEtale F') hFet
        let p := stackProjectiveBundleProj Z hZ.1 (stackFiniteLocallyFree_toEtale F') hFet
        let taut := stackTautologicalLineSubbundle Z hZ.1 F' hF'
        have hP : Good P :=
          ⟨stackProjectiveBundle_isDeligneMumford hZ.1 _ hFet,
            HodgeAtoms.stackProjectiveBundle_isSeparated hZ.1 hZ.2.1 _ hFet,
            stackProjectiveBundle_isFiniteType hZ.1 hZ.2.2 _ hFet⟩
        have hpFlat : IsFlatMorphismDMStacks p.left :=
          stackProjectiveBundle_isFlat hZ.1 _ hFet
        have hpDim : IsPureRelativeDimensionDMStacks p.left (k + 1) :=
          stackProjectiveBundle_isPureRelativeDimension hZ.1 _ (Nat.succ_pos (k + 1)) hFet
        obtain ⟨-, -, -, -, -, -, Q, qMap, hQrank, hcomp, hseq⟩ :=
          projectiveBundleGeometryA Z hZ (Nat.succ_pos (k + 1)) F' hF'
        apply sub_eq_zero.mp
        apply twistProjInjAux Z hZ F' hF' (m - ((k + 1 + 1 : ℕ) : ℤ))
        dsimp only
        rw [map_sub, sub_eq_zero]
        exact twistSuccApplyAux Z hZ P hP p hpFlat hpDim F' E' hF' hE' L' he
          taut.line Q taut.line_rank_eq hQrank
          (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
          (stackFiniteLocallyFree_toEtaleMap qMap) hcomp hseq ih m γ
          ((chernOperationsPart3DFlatPullback Z hZ E' (k + 1 + 1) hE').2 m (k + 1 + 1)
            (Nat.succ_pos (k + 1)) _ hFet γ)
          (fun j => (chernOperationsPart3DFlatPullback Z hZ F' (k + 1 + 1) hF').2 m j
            (Nat.succ_pos (k + 1)) _ hFet γ)
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, ⟨eM⟩⟩ := (chernOperationsPart3ELineBundleFormula Y hY L).1
    obtain ⟨e0⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 F M
    refine ⟨stackFiniteLocallyFree_tensor F M, ?_, ⟨?_⟩⟩
    · intro x t
      change ((F.pullback x) ⊗ (M.pullback x)).rank t = r
      rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hF x t, hM x t, mul_one]
    · exact e0 ≪≫ fromComm.mapIso
        (TauCeti.SheafOfModules.tensorProductCongrRight
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (M := toComm.obj (stackFiniteLocallyFree_toEtale F)) (toComm.mapIso eM))
  · intro E hE heE m γ
    exact key r Y hY F hF L E hE heE m γ

end HodgeAtoms.Stack

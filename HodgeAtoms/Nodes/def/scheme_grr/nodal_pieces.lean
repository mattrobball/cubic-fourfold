module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator.api
import HodgeAtoms.Nodes.«def».scheme_grr.disjoint_gysin
import HodgeAtoms.Nodes.«def».scheme_grr.line_vanishing
import HodgeAtoms.Nodes.«def».scheme_grr.character_iso
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalPushforwardRational

/-! # The nodal operator when the nodes are a disjoint union -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- Projection formula for the powers of the first Chern class of a line bundle. -/
theorem push_lineCap_pow (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] (f : X ⟶ Y) [IsProper f]
    (hf : f ≫ sY = sX) (L : Y.Modules) (M : X.Modules) [IsFiniteLocallyFree.{u, u, u} L]
    [IsFiniteLocallyFreeOfRank.{u, u, u} L 1] [IsFiniteLocallyFree.{u, u, u} M]
    [IsFiniteLocallyFreeOfRank.{u, u, u} M 1] (e : (Scheme.Modules.pullback f).obj L ≅ M) (n : ℕ)
    (z : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) :
    (lineCap C sY L ^ n) (rationalProperChowPushforward C sX sY (f := f) hf z) =
      rationalProperChowPushforward C sX sY (f := f) hf ((lineCap C sX M ^ n) z) := by
  have hr := isFiniteLocallyFreeOfRank_pullback_obj f L 1
  have : IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback f).obj L) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have h (z) : lineCap C sY L (rationalProperChowPushforward C sX sY (f := f) hf z) =
      rationalProperChowPushforward C sX sY (f := f) hf (lineCap C sX M z) := by
    rw [lineCap_eq_chernCharacter C sY L, lineCap_eq_chernCharacter C sX M,
      ← chernCharacter_iso C sX _ M e 1]
    exact LinearMap.congr_fun (push_chernCharacter C sX sY f hf L 1) z
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (congrArg _ (h z)).trans (ih _)

private theorem push_congr (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] {f f' : X ⟶ Y} [IsProper f]
    [IsProper f'] (e : f' = f) (h : f ≫ sY = sX)
    (z : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) :
    rationalProperChowPushforward C sX sY (f := f) h z =
      rationalProperChowPushforward C sX sY (f := f') (e ▸ h) z := by
  subst e
  rfl

private theorem neg_one_pow_apply {V : Type*} [AddCommGroup V] [Module ℚ V] (T : Module.End ℚ V)
    (i : ℕ) (x : V) : ((-1 : Module.End ℚ V) ^ i * T) x = (-1 : ℚ) ^ i • T x := by
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_smul]
    rfl

/-- The part of the nodal operator which comes from the nodes, when the nodes are the disjoint
union of schemes `Z x` with branches `L₁ x`, `L₂ x`. -/
theorem nodalOperator_pieces (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X)
    [LocallyOfFiniteType g] [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)]
    {J : Type} [Fintype J] (Z : J → Scheme.{u}) (ι : ∀ x, Z x ⟶ D.nodes)
    (hι : Nonempty (IsColimit (Cofan.mk D.nodes ι))) [∀ x, IsClosedImmersion (ι x ≫ D.inc)]
    (hx : ∀ x, IsRegularClosedImmersionOfCodim (ι x ≫ D.inc) 2) (L₁ L₂ : ∀ x, (Z x).Modules)
    (e₁ : ∀ x, (Scheme.Modules.pullback (ι x)).obj D.branchSeq.X₁ ≅ L₁ x)
    (e₂ : ∀ x, (Scheme.Modules.pullback (ι x)).obj D.branchSeq.X₃ ≅ L₂ x)
    [∀ x, IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₁ x))]
    [∀ x, IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₂ x))]
    [∀ x, IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₁ x)) 1]
    [∀ x, IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₂ x)) 1] (k : ℕ)
    (a : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) :
    nodalOperator C sX D g k a = (bernoulli k / k.factorial : ℚ) •
      ((lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing) ^ k) a +
        ∑ i ∈ Finset.range (k - 1), (-1 : ℚ) ^ i • ∑ x,
          rationalProperChowPushforward C (pullback.fst (ι x ≫ D.inc) g ≫ (ι x ≫ D.inc) ≫ sX) (g ≫ sX)
            (f := pullback.snd (ι x ≫ D.inc) g)
            (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
            ((lineCap C (pullback.fst (ι x ≫ D.inc) g ≫ (ι x ≫ D.inc) ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₁ x)) ^ i *
              lineCap C (pullback.fst (ι x ≫ D.inc) g ≫ (ι x ≫ D.inc) ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj (L₂ x)) ^ (k - 2 - i))
              (regularGysinAlong C sX (ι x ≫ D.inc) (hx x) g a))) := by
  have := D.closed
  have := D.left_rank
  have := D.right_rank
  rw [nodalOperator_eq]
  match k with
  | 0 =>
    rw [nodeCoeff_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
    simp
  | 1 =>
    rw [nodeCoeff_one, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, Finset.sum_range_zero,
      add_zero]
    rfl
  | k + 2 =>
    let p (x : J) : pullback (ι x ≫ D.inc) g ⟶ pullback D.inc g :=
      pullback.lift (pullback.fst _ _ ≫ ι x) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    have hp (x) : p x ≫ pullback.fst D.inc g = pullback.fst (ι x ≫ D.inc) g ≫ ι x :=
      pullback.lift_fst _ _ _
    have hp' (x) : p x ≫ pullback.snd D.inc g = pullback.snd (ι x ≫ D.inc) g := pullback.lift_snd _ _ _
    have hpc (x) : IsClosedImmersion (p x) := by
      have : IsClosedImmersion (p x ≫ pullback.snd D.inc g) := by rw [hp' x]; infer_instance
      exact IsClosedImmersion.of_comp (p x) (pullback.snd D.inc g)
    have E (M : D.nodes.Modules) (x) (N : (Z x).Modules) (e : (Scheme.Modules.pullback (ι x)).obj M ≅ N) :
        (Scheme.Modules.pullback (p x)).obj ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj M) ≅
          (Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).obj N :=
      (Scheme.Modules.pullbackComp (p x) (pullback.fst D.inc g)).app M ≪≫
        (Scheme.Modules.pullbackCongr (hp x)).app M ≪≫
        ((Scheme.Modules.pullbackComp (pullback.fst (ι x ≫ D.inc) g) (ι x)).app M).symm ≪≫
        (Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) g)).mapIso e
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    refine congrArg _ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, nodeCoeff_add_two, LinearMap.smul_apply, map_smul,
      LinearMap.sum_apply, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [neg_one_pow_apply, map_smul]
    refine congrArg _ ?_
    rw [regularGysinAlong_disjoint C sX D.inc D.regular Z ι hι hx g p hp hp' a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      push_lineCap_pow C _ _ (p x) _ _ _ (E D.branchSeq.X₃ x (L₂ x) (e₂ x)),
      push_lineCap_pow C _ _ (p x) _ _ _ (E D.branchSeq.X₁ x (L₁ x) (e₁ x)),
      push_congr C _ _ (hp' x)]
    exact rationalProperChowPushforward_comp C _ _ _ _ _ _

end HodgeAtoms.SchemeGRR

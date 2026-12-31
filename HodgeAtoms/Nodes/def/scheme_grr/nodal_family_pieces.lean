module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_family
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_pieces

/-! # Riemann--Roch for a family of nodal curves whose nodes are a disjoint union -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules RelativeDimension)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "cap(" C "," s "," N "," l ")" => rationalChowCap C (gysinSystemOfInvertible C) s
  (Nat.cast (R := ℤ) l)
  (chernCharacterOfFiniteLocallyFree C s N l)

private theorem sum_antidiagonal {V : Type*} [AddCommMonoid V] (p : ℕ) (f : ℕ → ℕ → V) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + 1), f a.1 a.2 =
      ∑ z : Fin (p + 2), f (p + 1 - z.val) z.val := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    ← Finset.sum_range (fun k => f (p + 1 - k) k)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f j i) (p + 1)

private theorem map_pieces {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : V →ₗ[ℚ] W) {J : Type} [Fintype J] (b : ℚ) (k : ℕ) (X : V) (Y : ℕ → J → V) :
    P (b • (X + ∑ i ∈ Finset.range (k - 1), (-1 : ℚ) ^ i • ∑ x, Y i x)) =
      b • (P X + ∑ i ∈ Finset.range (k - 1), (-1 : ℚ) ^ i • ∑ x, P (Y i x)) := by
  simp only [map_smul, map_add, map_sum]

/-- Riemann--Roch for a family of nodal curves `q' : W ⟶ T` which is a base change along
`t : T ⟶ V` of a family `q : X ⟶ V` embedded in a projective space over `V`, when the nodes of `X`
are the disjoint union of schemes `Z x` with branches `L₁ x`, `L₂ x`: the Chern character of the
direct image is the Bernoulli sum of the terms of the dualizing class and of the schemes `Z x`. -/
theorem nodalFamily_pieces (C : ChowSituation.{u}) {X V T W : Scheme.{u}} (sV : V ⟶ C.S)
    [LocallyOfFiniteType sV] [CompactSpace V] (q : X ⟶ V) [Flat q] [IsProper q]
    (hq : RelativeDimension q 1) (r : ℕ)
    (i : X ⟶ projectiveSpaceOver (r + 1) V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + 1) V ↘ V) = q)
    (hreg : IsRegularClosedImmersionOfCodim i r) (D : NodalResolution X r (r + 2))
    (eN : D.normal ≅ dualSheaf (conormalModule i))
    (eL : D.hyper ≅ (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1))
    (t : T ⟶ V) [LocallyOfFiniteType t] [CompactSpace T] (k : W ⟶ X) (q' : W ⟶ T)
    (sqW : IsPullback k q' q t) [LocallyOfFiniteType k] [Flat q'] [IsProper q']
    (hT : RelativeDimension q' 1)
    (G : W.Modules) [IsFiniteLocallyFree.{u, u, u} G]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback k).obj D.dualizing)]
    (hG : HasDefinedChernClasses ((derivedPushforwardModules q').obj
      ((DerivedCategory.singleFunctor W.Modules 0).obj G)))
    {J : Type} [Fintype J] (Z : J → Scheme.{u}) (ι : ∀ x, Z x ⟶ D.nodes)
    (hι : Nonempty (IsColimit (Cofan.mk D.nodes ι))) [∀ x, IsClosedImmersion (ι x ≫ D.inc)]
    (hx : ∀ x, IsRegularClosedImmersionOfCodim (ι x ≫ D.inc) 2) (L₁ L₂ : ∀ x, (Z x).Modules)
    (e₁ : ∀ x, (Scheme.Modules.pullback (ι x)).obj D.branchSeq.X₁ ≅ L₁ x)
    (e₂ : ∀ x, (Scheme.Modules.pullback (ι x)).obj D.branchSeq.X₃ ≅ L₂ x)
    [∀ x, IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₁ x))]
    [∀ x, IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₂ x))]
    [∀ x, IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₁ x)) 1]
    [∀ x, IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₂ x)) 1] (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (t ≫ sV) j)
    (h : q' ≫ t ≫ sV = k ≫ q ≫ sV)
    (w : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (k ≫ q ≫ sV) j)
    (hw : w = rationalProperChowPushforward C (q' ≫ t ≫ sV) (k ≫ q ≫ sV) (f := 𝟙 _)
      (by rw [Category.id_comp, h]) (flatPull C (t ≫ sV) q' 1 hT β)) :
    rationalChowCap C (gysinSystemOfInvertible C) (t ≫ sV) p
        (perfectChernCharacterComponent C (t ≫ sV) hG p) β =
      ∑ z : Fin (p + 2), (bernoulli z.val / z.val.factorial : ℚ) •
        (rationalProperChowPushforward C (k ≫ q ≫ sV) (t ≫ sV) (f := q') h
            (cap(C, k ≫ q ≫ sV, G, p + 1 - z.val) ((lineCap C (k ≫ q ≫ sV)
              ((Scheme.Modules.pullback k).obj D.dualizing) ^ z.val) w)) +
          ∑ i ∈ Finset.range (z.val - 1), (-1 : ℚ) ^ i • ∑ x,
            rationalProperChowPushforward C (k ≫ q ≫ sV) (t ≫ sV) (f := q') h
              (cap(C, k ≫ q ≫ sV, G, p + 1 - z.val)
                (rationalProperChowPushforward C
                  (pullback.fst (ι x ≫ D.inc) k ≫ (ι x ≫ D.inc) ≫ q ≫ sV) (k ≫ q ≫ sV)
                  (f := pullback.snd (ι x ≫ D.inc) k)
                  (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
                  ((lineCap C (pullback.fst (ι x ≫ D.inc) k ≫ (ι x ≫ D.inc) ≫ q ≫ sV)
                      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₁ x)) ^ i *
                    lineCap C (pullback.fst (ι x ≫ D.inc) k ≫ (ι x ≫ D.inc) ≫ q ≫ sV)
                      ((Scheme.Modules.pullback (pullback.fst (ι x ≫ D.inc) k)).obj (L₂ x)) ^
                        (z.val - 2 - i))
                    (regularGysinAlong C (q ≫ sV) (ι x ≫ D.inc) (hx x) k w))))) := by
  have := D.left_rank
  have := D.right_rank
  have : IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc k)).obj D.branchSeq.X₁) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have : IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc k)).obj D.branchSeq.X₃) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  refine (nodalFamily_square C sV q hq r i hi hreg D eN eL t k q' sqW hT G hG p β).trans ?_
  rw [← hw, map_sum, sum_antidiagonal p (fun a b => rationalProperChowPushforward C (k ≫ q ≫ sV)
    (t ≫ sV) (f := q') h (cap(C, k ≫ q ≫ sV, G, a) (nodalOperator C (q ≫ sV) D k b w)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [nodalOperator_pieces C (q ≫ sV) D k Z ι hι hx L₁ L₂ e₁ e₂ z.val w]
  exact map_pieces (rationalProperChowPushforward C (k ≫ q ≫ sV) (t ≫ sV) (f := q') h ∘ₗ
    cap(C, k ≫ q ≫ sV, G, p + 1 - z.val)) _ _ _ _

end HodgeAtoms.SchemeGRR

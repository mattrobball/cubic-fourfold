module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection

import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_product
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_pow
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.comm
import Mathlib.Tactic.Abel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_monomial_degree_public.bidegreeMonomialDegree

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The expansion of the fourfold bidegree intersection into monomial degrees: with `x` and `y`
the pullback hyperplane caps of the two factors, `(3x)(2x+y)(x+2y)(3y) = 18 x³y + 45 x²y² + 18
xy³`, so on `P³ × P¹` and on `P² × P²` the top intersection number is `18` times the `x³y`
monomial degree plus `45` times the `x²y²` monomial degree plus `18` times the `xy³` monomial
degree. -/
@[blueprint "bidegree_top_intersection_expansion"]
theorem bidegreeTopIntersection_expansion :
    bidegreeTopIntersection 3 1 rfl =
        18 * bidegreeMonomialDegree 3 1 3 1 rfl + 45 * bidegreeMonomialDegree 3 1 2 2 rfl +
          18 * bidegreeMonomialDegree 3 1 1 3 rfl ∧
      bidegreeTopIntersection 2 2 rfl =
        18 * bidegreeMonomialDegree 2 2 3 1 rfl + 45 * bidegreeMonomialDegree 2 2 2 2 rfl +
          18 * bidegreeMonomialDegree 2 2 1 3 rfl := by
  have expand (a b : ℕ) (h : a + b = 4) (h' : (3 : ℤ) + 1 = ((a + b : ℕ) : ℤ)) :
      bidegreeTopIntersection a b h =
        18 * bidegreeMonomialDegree a b 3 1 h' +
        45 * bidegreeMonomialDegree a b 2 2 h' +
        18 * bidegreeMonomialDegree a b 1 3 h' := by
    let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    let : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
    have : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
    have : CompactSpace W := (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
    let Xb : InvertibleSheaf W :=
      (InvertibleSheaf.pullback (pullback.fst _ _)).obj (standardProjectiveO1 a).2
    let Yb : InvertibleSheaf W :=
      (InvertibleSheaf.pullback (pullback.snd _ _)).obj (standardProjectiveO1 b).2
    have := Xb.property
    have := Yb.property
    let x (n : ℤ) : ChowGroup W (n + 1) →+ ChowGroup W n :=
      Chow.ChowGroup.chernCap ℂ Xb.obj
    let y (n : ℤ) : ChowGroup W (n + 1) →+ ChowGroup W n :=
      Chow.ChowGroup.chernCap ℂ Yb.obj
    let bundle (i j : ℕ) : InvertibleSheaf W :=
      bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
        (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j
    let cap (i j : ℕ) (n : ℤ) : ChowGroup W (n + 1) →+ ChowGroup W n :=
      haveI := (bundle i j).property
      Chow.ChowGroup.chernCap ℂ (bundle i j).obj
    let fundAt (n : ℤ) : ChowGroup W n := cycleClass (Chow.closedSubschemeCycle (𝟙 W) n)
    let fund := fundAt 4
    let degree : ChowGroup W 0 →+ ℤ := (Chow.properDegreeOfZeroCycles ℂ W).1

    have cap_add (i j : ℕ) (n : ℤ) (β : ChowGroup W (n + 1)) :
        cap i j n β = i • x n β + j • y n β := by
      have hb : bundle i j =
          InvertibleSheaf.tensorProduct (TauCeti.tensorPow Xb i) (TauCeti.tensorPow Yb j) :=
        bidegreeLineBundle_def _ _ _ _ _ _ _
      dsimp only [cap, x, y]
      simp only [hb, Chow.ChowGroup.chernCap_tensorProduct, Chow.ChowGroup.chernCap_tensorPow]
    have cap_comm (β : ChowGroup W 3) : y 1 (x 2 β) = x 1 (y 2 β) :=
      Chow.ChowGroup.chernCap_comm ℂ Xb.obj Yb.obj (n := 1) β
    have cap_expansion :
        cap 3 0 0 (cap 2 1 1 (cap 1 2 2 (cap 0 3 3 fund))) =
          (18 : ℕ) • x 0 (x 1 (x 2 (y 3 fund))) +
          (45 : ℕ) • x 0 (x 1 (y 2 (y 3 fund))) +
          (18 : ℕ) • x 0 (y 1 (y 2 (y 3 fund))) := by
      simp only [cap_add, zero_nsmul, zero_add, add_zero, map_add, map_nsmul,
        smul_add, smul_smul, Nat.reduceMul, cap_comm]
      abel
    have top_eq : bidegreeTopIntersection a b h =
        degree (cap 3 0 0 (cap 2 1 1 (cap 1 2 2 (cap 0 3 3 fund)))) := by
      rfl
    have monomial_eq (p q : ℕ) (hpq : (p : ℤ) + (q : ℤ) = ((a + b : ℕ) : ℤ)) :
        bidegreeMonomialDegree a b p q hpq =
          degree (monoCap ℂ W Xb.obj Yb.obj p q (fundAt ((p : ℤ) + (q : ℤ)))) :=
      bidegreeMonomialDegree_def a b p q hpq
    have monomial_31 :
        bidegreeMonomialDegree a b 3 1 h' = degree (x 0 (x 1 (x 2 (y 3 fund)))) := by
      rw [monomial_eq, monoCap_def]
      change degree (ChernOperators.chernCapPow ℂ Xb.obj 3 0
        (ChernOperators.chernCapPow ℂ Yb.obj 1 3 fund)) = _
      rw [ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 2 0,
        ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 1 0,
        ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 0 0,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 0 3]
      simp only [ChernOperators.chernCapPow_zero_apply]
      rfl
    have monomial_22 :
        bidegreeMonomialDegree a b 2 2 h' = degree (x 0 (x 1 (y 2 (y 3 fund)))) := by
      rw [monomial_eq, monoCap_def]
      change degree (ChernOperators.chernCapPow ℂ Xb.obj 2 0
        (ChernOperators.chernCapPow ℂ Yb.obj 2 2 fund)) = _
      rw [ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 1 0,
        ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 0 0,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 1 2,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 0 2]
      simp only [ChernOperators.chernCapPow_zero_apply]
      rfl
    have monomial_13 :
        bidegreeMonomialDegree a b 1 3 h' = degree (x 0 (y 1 (y 2 (y 3 fund)))) := by
      rw [monomial_eq, monoCap_def]
      change degree (ChernOperators.chernCapPow ℂ Xb.obj 1 0
        (ChernOperators.chernCapPow ℂ Yb.obj 3 1 fund)) = _
      rw [ChernOperators.chernCapPow_succ_apply ℂ Xb.obj 0 0,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 2 1,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 1 1,
        ChernOperators.chernCapPow_succ_apply ℂ Yb.obj 0 1]
      simp only [ChernOperators.chernCapPow_zero_apply]
      rfl
    rw [top_eq, cap_expansion, monomial_31, monomial_22, monomial_13]
    simp only [map_add, map_nsmul, nsmul_eq_mul]
    rfl
  exact ⟨expand 3 1 rfl rfl, expand 2 2 rfl rfl⟩

end HodgeAtoms

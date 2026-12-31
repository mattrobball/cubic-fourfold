module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_node
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_family_pieces

/-! # The cover formula from a nodal resolution of the ambient curve -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped Bicategory Pseudofunctor.StrongTrans Classical TensorProduct

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
set_option quotPrecheck false in
local notation "CS[" s "]" => DirectSum ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ s j)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

private theorem sum_split {α β V : Type*} [AddCommMonoid V] [Fintype α] (S : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] [Fintype {x : α × β // x.2 ∈ S ∧ p x.1 x.2}]
    (f : ∀ a b, p a b → V) :
    ∑ a, ∑ b ∈ S, (if h : p a b then f a b h else 0) =
      ∑ x : {x : α × β // x.2 ∈ S ∧ p x.1 x.2}, f x.1.1 x.1.2 x.2.2 := by
  let g (x : α × β) : V := if h : p x.1 x.2 then f x.1 x.2 h else 0
  have h1 : ∑ x : {x : α × β // x.2 ∈ S ∧ p x.1 x.2}, f x.1.1 x.1.2 x.2.2 =
      ∑ x : {x : α × β // x.2 ∈ S ∧ p x.1 x.2}, g x.1 :=
    Finset.sum_congr rfl fun x _ => (dite_eq_left x.2.2).symm
  rw [h1, ← Finset.sum_subtype ((Finset.univ ×ˢ S).filter fun x => p x.1 x.2) (by simp) g,
    ← Finset.sum_product' Finset.univ S (fun a b => if h : p a b then f a b h else 0)]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' =>
    dite_eq_right fun h => hx' (Finset.mem_filter.2 ⟨hx, h⟩)).symm

private theorem sign_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {J : Type*} [Fintype J] (k : ℕ)
    (X : V) (Y : ℕ → J → V) :
    (bernoulli k / (k.factorial : ℚ)) • (X + ∑ m ∈ Finset.range (k-1), (-1 : ℤ)^m • ∑ x,
        (-1 : ℚ) ^ (m + (k-2-m)) • Y m x) =
      (bernoulli k / (k.factorial : ℚ)) • (X + ∑ m ∈ Finset.range (k-1), (-1 : ℚ)^m • ∑ x, Y m x) := by
  by_cases hk : Odd k ∧ 1 < k
  · rw [bernoulli_eq_zero_of_odd hk.1 hk.2, zero_div, zero_smul, zero_smul]
  · congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have h2 : m + (k - 2 - m) = k - 2 := by omega
    have he : Even (k - 2) := by
      rcases Nat.even_or_odd k with h | h
      · exact h.tsub (by decide)
      · exact absurd ⟨h, by omega⟩ hk
    rw [h2, he.neg_one_pow]
    simp only [one_smul]
    rw [← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rfl

private theorem sum_compare {V V' α β : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V']
    [Module ℚ V'] (Φ : V →ₗ[ℚ] V') [Fintype α] (S : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] [Fintype {x : α × β // x.2 ∈ S ∧ p x.1 x.2}] (t : ℕ)
    (M : ℕ → V) (T : ∀ a b, p a b → ℕ → ℕ → V) (X : Fin (t+2) → V')
    (Y : Fin (t+2) → ℕ → {x : α × β // x.2 ∈ S ∧ p x.1 x.2} → V') (hX : ∀ z, Φ (M z.val) = X z)
    (hY : ∀ (z : Fin (t+2)) m x, Φ (T x.1.1 x.1.2 x.2.2 z.val m) =
      (-1 : ℚ) ^ (m + (z.val-2-m)) • Y z m x) :
    ∑ z : Fin (t+2), (bernoulli z.val / (z.val.factorial : ℚ)) •
        (X z + ∑ m ∈ Finset.range (z.val-1), (-1 : ℚ)^m • ∑ x, Y z m x) =
      Φ (∑ z : Fin (t+2), (bernoulli z.val / (z.val.factorial : ℚ)) •
        (M z.val + ∑ m ∈ Finset.range (z.val-1), (-1 : ℤ)^m • ∑ a, ∑ b ∈ S,
          if h : p a b then T a b h z.val m else 0)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine (sign_sum z.val (X z) (Y z)).symm.trans ?_
  rw [map_smul, map_add, map_sum, hX z]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ => ?_))
  rw [map_zsmul, sum_split S p, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => (hY z m x).symm)

section

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
  {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
  (sX : c.ambientCurve.left ⟶ B₀) [LocallyOfFiniteType sX] [LocallyOfFiniteType c.incCurve.left]

/-- The Chern character of a bundle on the curve of a cover, then the pushforward to the base. -/
def qrrFlowGRRCoverPush [IsProper c.proj.left] (sT : c.base.left ⟶ B₀) [LocallyOfFiniteType sT]
    (w : c.proj.left ≫ sT = c.incCurve.left ≫ sX) (N : c.curve.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N] (l : ℕ) : CS[c.incCurve.left ≫ sX] →ₗ[ℚ] CS[sT] :=
  Stacks.Chow.rationalProperChowPushforward C₀ (c.incCurve.left ≫ sX) sT (f := c.proj.left) w ∘ₗ
    Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) (c.incCurve.left ≫ sX) l
      (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ (c.incCurve.left ≫ sX) N l)

/-- The operator of a closed subscheme `Z` of the ambient curve with two line bundles on the curve
of a cover. -/
def qrrFlowGRRCoverNode {Z : Scheme.{0}} (inc : Z ⟶ c.ambientCurve.left)
    [AlgebraicGeometry.IsClosedImmersion inc] (hreg : IsRegularClosedImmersionOfCodim inc 2)
    (L₁ L₂ : Z.Modules)
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁)]
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂)] (a b : ℕ) :
    Module.End ℚ CS[c.incCurve.left ≫ sX] :=
  Stacks.Chow.rationalProperChowPushforward C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
      (c.incCurve.left ≫ sX) (f := pullback.snd inc c.incCurve.left)
      (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) ∘ₗ
    (SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
        ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁) ^ a *
      SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
        ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂) ^ b) ∘ₗ
    SchemeGRR.regularGysinAlong C₀ sX inc hreg c.incCurve.left

theorem qrrFlowGRRCoverPush_apply [IsProper c.proj.left] (sT : c.base.left ⟶ B₀)
    [LocallyOfFiniteType sT] (w : c.proj.left ≫ sT = c.incCurve.left ≫ sX) (N : c.curve.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N] (l : ℕ) (v : CS[c.incCurve.left ≫ sX]) :
    qrrFlowGRRCoverPush c sX sT w N l v =
      Stacks.Chow.rationalProperChowPushforward C₀ (c.incCurve.left ≫ sX) sT (f := c.proj.left) w
        (Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀)
          (c.incCurve.left ≫ sX) l
          (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ (c.incCurve.left ≫ sX) N l) v) := by
  rfl

theorem qrrFlowGRRCoverNode_apply {Z : Scheme.{0}} (inc : Z ⟶ c.ambientCurve.left)
    [AlgebraicGeometry.IsClosedImmersion inc] (hreg : IsRegularClosedImmersionOfCodim inc 2)
    (L₁ L₂ : Z.Modules)
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁)]
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂)] (a b : ℕ)
    (v : CS[c.incCurve.left ≫ sX]) :
    qrrFlowGRRCoverNode c sX inc hreg L₁ L₂ a b v =
      Stacks.Chow.rationalProperChowPushforward C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
        (c.incCurve.left ≫ sX) (f := pullback.snd inc c.incCurve.left)
        (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
        ((SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁) ^ a *
          SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂) ^ b)
          (SchemeGRR.regularGysinAlong C₀ sX inc hreg c.incCurve.left v)) := by
  rfl

end

/-- The index on a cover is the Bernoulli sum of the operators on schemes. -/
theorem qrrFlowGRRCover_index {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
    [IsLocallyNoetherian c.curve.left] [IsLocallyNoetherian c.base.left]
    [IsLocallyNoetherian c.ambientCurve.left] [CompactSpace c.ambientBase.left]
    [CompactSpace c.base.left] [LocallyOfFiniteType c.ambientBase.hom]
    [Flat c.ambientProj.left] [IsProper c.ambientProj.left]
    [LocallyOfFiniteType c.incBase.left] [LocallyOfFiniteType c.incCurve.left] [Flat c.proj.left]
    [IsProper c.proj.left] [PureRelativeDimension 1 c.proj.left]
    (hrd : Stacks.AlgebraicGeometry.RelativeDimension c.ambientProj.left 1)
    (hT : Stacks.AlgebraicGeometry.RelativeDimension c.proj.left 1)
    [AlgebraicGeometry.IsClosedImmersion c.embed]
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    {U : StableMapUniversalCurve F (n+1) β}
    (R : StableMapIndexResolution U (hM(F,n+1,β)).1 ((normalChartEtaleModule F.scheme).obj V.obj))
    (hreg : IsRegularClosedImmersionOfCodim c.embed c.codim)
    (Q : SchemeGRR.NodalResolution c.ambientCurve.left c.codim (c.codim+2))
    (eN : Q.normal ≅ dualSheaf (conormalModule c.embed))
    (eL : Q.hyper ≅ (Scheme.Modules.pullback c.embed).obj (twistOver (c.codim+1) c.ambientBase.left 1))
    {J : Type} [Fintype J] (Z : J → Scheme.{0})
    (ι : ∀ x, Z x ⟶ Q.nodes) (hι : Nonempty (IsColimit (Cofan.mk Q.nodes ι)))
    [∀ x, AlgebraicGeometry.IsClosedImmersion (ι x ≫ Q.inc)]
    (hx : ∀ x, IsRegularClosedImmersionOfCodim (ι x ≫ Q.inc) 2)
    [IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback c.incCurve.left).obj Q.dualizing)]
    [∀ x, IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst (ι x ≫ Q.inc)
      c.incCurve.left)).obj ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₁))]
    [∀ x, IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst (ι x ≫ Q.inc)
      c.incCurve.left)).obj ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₃))]
    (N : c.curve.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN' : Nonempty (((qrrFlowGRRExtraBundle c.map E).pullback ⟨c.curve.left, ⟨⟨𝟙 _⟩⟩⟩).obj ≅ N))
    (eC : c.curve.hom = c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom)
    (eT : c.base.hom = c.incBase.left ≫ c.ambientBase.hom)
    (w : c.proj.left ≫ c.incBase.left ≫ c.ambientBase.hom =
      c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom) (t : ℕ) (y : CH[h(c.base)])
    (W : CS[c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom])
    (hW : W = qrrFlowGRRScheme c.curve (c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom) eC
      (qrrFlowGRRPull c.hcurve c.hbase c.stackProj c.flatProj 1 c.pureProj y)) :
    qrrFlowGRRScheme c.base (c.incBase.left ≫ c.ambientBase.hom) eT
        (qrrFlowGRRIndexAlong R c.hbase c.chart t y) =
      ∑ z : Fin (t+2), (bernoulli z.val / (z.val.factorial : ℚ)) •
        (qrrFlowGRRCoverPush c (c.ambientProj.left ≫ c.ambientBase.hom) _ w N (t + 1 - z.val)
            ((SchemeGRR.lineCap C₀ (c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom)
              ((Scheme.Modules.pullback c.incCurve.left).obj Q.dualizing) ^ z.val) W) +
          ∑ m ∈ Finset.range (z.val-1), (-1 : ℚ)^m • ∑ x,
            qrrFlowGRRCoverPush c (c.ambientProj.left ≫ c.ambientBase.hom) _ w N (t + 1 - z.val)
              (qrrFlowGRRCoverNode c (c.ambientProj.left ≫ c.ambientBase.hom) (ι x ≫ Q.inc) (hx x)
                ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₁)
                ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₃) m (z.val-2-m) W)) := by
  have := Q.left_rank
  have := Q.right_rank
  obtain ⟨hG, hI⟩ := qrrFlowGRRScheme_index stable V E ⟨e⟩ R c.curve c.base
    (c.incBase.left ≫ c.ambientBase.hom) eT c.hbase c.proj.left c.map c.chart
    (by rw [← c.stackProj_left]; exact c.square) N eN'
  have hW' := hW.trans (qrrFlowGRRScheme_pull_curve c.curve c.base
    (c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom) eC
    (c.incBase.left ≫ c.ambientBase.hom) eT c.proj.left w c.hcurve c.hbase c.stackProj
    c.stackProj_left hT c.flatProj c.pureProj y)
  have h := (hI t y).trans (SchemeGRR.nodalFamily_pieces (Stacks.Chow.fieldChowSituation ℂ)
    c.ambientBase.hom c.ambientProj.left hrd c.codim c.embed c.embed_proj hreg Q eN eL c.incBase.left
    c.incCurve.left c.proj.left c.pull hT N hG Z ι hι hx
    (fun x => (Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₁)
    (fun x => (Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₃) (fun x => Iso.refl _)
    (fun x => Iso.refl _) t _ w W hW')
  refine h.trans (Finset.sum_congr rfl fun z _ => congrArg _ (congrArg₂ (· + ·) ?_
    (Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun x _ => ?_))))
  · exact (qrrFlowGRRCoverPush_apply ..).symm
  · rw [qrrFlowGRRCoverPush_apply, qrrFlowGRRCoverNode_apply]

/-- The term of the dualizing class, as an operator on schemes. -/
theorem qrrFlowGRRCover_mainPush {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
    [IsLocallyNoetherian c.curve.left] [IsLocallyNoetherian c.base.left] [IsProper c.proj.left]
    [LocallyOfFiniteType c.incCurve.left] (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (L : SheafOfModules.{1} (structureSheaf M(F,n+2,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+2,β).X.toSchPseudofunctor) L)
    (ω : c.ambientCurve.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback c.incCurve.left).obj ω)]
    (B : StackFiniteLocallyFreeModule h(c.curve).X) (hB : ∀ x t, (B.pullback x).rank t = 1)
    (eB : QrrFlowGRRPullbackLine c.map c.hcurve hM(F,n+2,β) L B)
    (eW : Nonempty ((B.pullback ⟨c.curve.left, ⟨⟨𝟙 c.curve.left⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback c.incCurve.left).obj ω))
    (sX : c.ambientCurve.left ⟶ B₀) [LocallyOfFiniteType sX] (eC : c.curve.hom = c.incCurve.left ≫ sX)
    (sT : c.base.left ⟶ B₀) [LocallyOfFiniteType sT] (eT : c.base.hom = sT)
    (w : c.proj.left ≫ sT = c.incCurve.left ≫ sX) (N : c.curve.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle c.map E).pullback ⟨c.curve.left, ⟨⟨𝟙 _⟩⟩⟩).obj ≅ N))
    (k l : ℕ) (y : CH[h(c.base)]) :
    qrrFlowGRRScheme c.base sT eT (qrrFlowGRRMainAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
        c.pureProj c.properProj E r hr L hL k l y) =
      qrrFlowGRRCoverPush c sX sT w N l ((SchemeGRR.lineCap C₀ (c.incCurve.left ≫ sX)
        ((Scheme.Modules.pullback c.incCurve.left).obj ω) ^ k)
          (qrrFlowGRRScheme c.curve (c.incCurve.left ≫ sX) eC
            (qrrFlowGRRPull c.hcurve c.hbase c.stackProj c.flatProj 1 c.pureProj y))) :=
  qrrFlowGRRScheme_main c.curve c.base (c.incCurve.left ≫ sX) eC sT eT c.proj.left w c.hcurve
    c.hbase c.map c.stackProj c.stackProj_left c.properProj c.flatProj c.pureProj E r hr N eN L hL B hB
    eB _ eW k l y

/-- The term of the nodes of one splitting type, as an operator on schemes. -/
theorem qrrFlowGRRCover_termPush {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
    {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (h : d₁ + d₂ = δ) [IsLocallyNoetherian c.curve.left] [IsLocallyNoetherian c.base.left]
    [IsLocallyNoetherian c.ambientCurve.left] [IsProper c.proj.left]
    [LocallyOfFiniteType c.incCurve.left] (sX : c.ambientCurve.left ⟶ B₀) [LocallyOfFiniteType sX]
    (eX : c.ambientCurve.hom = sX) (eC : c.curve.hom = c.incCurve.left ≫ sX) (sT : c.base.left ⟶ B₀)
    [LocallyOfFiniteType sT] (eT : c.base.hom = sT) (w : c.proj.left ≫ sT = c.incCurve.left ≫ sX)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : c.curve.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle c.map E).pullback ⟨c.curve.left, ⟨⟨𝟙 _⟩⟩⟩).obj ≅ N))
    {Z : Scheme.{0}} (inc : Z ⟶ c.ambientCurve.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (hreg : IsRegularClosedImmersionOfCodim inc 2) (L₁ L₂ : Z.Modules)
    (H : QrrFlowGRRNodePiece c D h inc L₁ L₂)
    [IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁) 1]
    [IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂) 1]
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁)]
    [IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂)]
    (l a b : ℕ) (y : CH[h(c.base)]) :
    qrrFlowGRRScheme c.base sT eT (D.termAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
        c.pureProj c.properProj E r hr l a b y) =
      (-1 : ℚ) ^ (a + b) • qrrFlowGRRCoverPush c sX sT w N l
        (qrrFlowGRRCoverNode c sX inc hreg L₁ L₂ a b
          (qrrFlowGRRScheme c.curve (c.incCurve.left ≫ sX) eC
            (qrrFlowGRRPull c.hcurve c.hbase c.stackProj c.flatProj 1 c.pureProj y))) := by
  refine (qrrFlowGRRCover_term c D h sX eX eC sT eT w E r hr N eN inc hreg L₁ L₂ H l a b y).trans ?_
  rw [map_smul, map_smul]
  rfl

/-- The formula for a cover from a nodal resolution of the ambient curve: the Chern character of the
index is the Bernoulli sum of the terms of the dualizing class and of the nodes. -/
theorem qrrFlowGRRCover_sum {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
    [IsLocallyNoetherian c.curve.left] [IsLocallyNoetherian c.base.left]
    [IsLocallyNoetherian c.ambientCurve.left] [CompactSpace c.ambientBase.left]
    [CompactSpace c.base.left] [LocallyOfFiniteType c.ambientBase.hom]
    [Flat c.ambientProj.left] [IsProper c.ambientProj.left]
    [LocallyOfFiniteType c.incBase.left] [LocallyOfFiniteType c.incCurve.left] [Flat c.proj.left]
    [IsProper c.proj.left] [PureRelativeDimension 1 c.proj.left]
    (hrd : Stacks.AlgebraicGeometry.RelativeDimension c.ambientProj.left 1)
    (hT : Stacks.AlgebraicGeometry.RelativeDimension c.proj.left 1)
    [AlgebraicGeometry.IsClosedImmersion c.embed]
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    {U : StableMapUniversalCurve F (n+1) β}
    (R : StableMapIndexResolution U (hM(F,n+1,β)).1 ((normalChartEtaleModule F.scheme).obj V.obj))
    (S : Finset (H₂(A) × H₂(A)))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = δ →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2)
    (L : SheafOfModules.{1} (structureSheaf M(F,n+2,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+2,β).X.toSchPseudofunctor) L)
    (hreg : IsRegularClosedImmersionOfCodim c.embed c.codim)
    (Q : SchemeGRR.NodalResolution c.ambientCurve.left c.codim (c.codim+2))
    (eN : Q.normal ≅ dualSheaf (conormalModule c.embed))
    (eL : Q.hyper ≅ (Scheme.Modules.pullback c.embed).obj (twistOver (c.codim+1) c.ambientBase.left 1))
    (B : StackFiniteLocallyFreeModule h(c.curve).X) (hB : ∀ x t, (B.pullback x).rank t = 1)
    (eB : QrrFlowGRRPullbackLine c.map c.hcurve hM(F,n+2,β) L B)
    (eW : Nonempty ((B.pullback ⟨c.curve.left, ⟨⟨𝟙 c.curve.left⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback c.incCurve.left).obj Q.dualizing))
    [Fintype {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
      (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)}]
    (Z : {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
      (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)} → Scheme.{0})
    (ι : ∀ x, Z x ⟶ Q.nodes) (hι : Nonempty (IsColimit (Cofan.mk Q.nodes ι)))
    [∀ x, AlgebraicGeometry.IsClosedImmersion (ι x ≫ Q.inc)]
    (hx : ∀ x, IsRegularClosedImmersionOfCodim (ι x ≫ Q.inc) 2)
    (hZ : ∀ x, QrrFlowGRRNodePiece c (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) x.2.2.1 (ι x ≫ Q.inc)
      ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₁)
      ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₃))
    (sT : c.base.left ⟶ B₀) (hsT : sT = c.incBase.left ≫ c.ambientBase.hom)
    (eT : c.base.hom = sT) [LocallyOfFiniteType sT] (t : ℕ) (y : CH[h(c.base)]) :
    qrrFlowGRRScheme c.base sT eT (qrrFlowGRRIndexAlong R c.hbase c.chart t y) =
      qrrFlowGRRScheme c.base sT eT (∑ z : Fin (t+2), (bernoulli z.val / (z.val.factorial : ℚ)) •
          (qrrFlowGRRMainAlong c.hcurve c.hbase c.map c.stackProj c.flatProj c.pureProj c.properProj
              E r hr L hL z.val (t + 1 - z.val) y +
            ∑ m ∈ Finset.range (z.val-1), (-1 : ℤ)^m • ∑ I : Finset (Fin n), ∑ d ∈ S,
              if h : d.1 + d.2 = δ ∧ (d.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧ (d.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)
              then (D I d h.1 h.2.1 h.2.2).termAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
                c.pureProj c.properProj E r hr (t + 1 - z.val) m (z.val-2-m) y else 0)) := by
  subst hsT
  have eX : c.ambientCurve.hom = c.ambientProj.left ≫ c.ambientBase.hom := (Over.w c.ambientProj).symm
  have eC : c.curve.hom = c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom := by
    rw [← eX]; exact (Over.w c.incCurve).symm
  have w : c.proj.left ≫ c.incBase.left ≫ c.ambientBase.hom =
      c.incCurve.left ≫ c.ambientProj.left ≫ c.ambientBase.hom := by
    rw [← eT, ← eC]; exact Over.w c.proj
  let G := ((qrrFlowGRRExtraBundle c.map E).pullback ⟨c.curve.left, ⟨⟨𝟙 c.curve.left⟩⟩⟩).obj
  have fG : IsFiniteLocallyFree.{0, 0, 0} G := qrrFlowGRRSchemeBundle_free _
  have := Q.dualizing_rank
  have := Q.left_rank
  have := Q.right_rank
  have fW : IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback c.incCurve.left).obj Q.dualizing) :=
    IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have f₁ (x) : IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst (ι x ≫ Q.inc)
      c.incCurve.left)).obj ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₁)) :=
    IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have f₂ (x) : IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst (ι x ≫ Q.inc)
      c.incCurve.left)).obj ((Scheme.Modules.pullback (ι x)).obj Q.branchSeq.X₃)) :=
    IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  refine (qrrFlowGRRCover_index c hrd hT V E e R hreg Q eN eL Z ι hι hx G ⟨Iso.refl _⟩ eC eT w t y _
    rfl).trans ?_
  refine sum_compare (qrrFlowGRRScheme c.base (c.incBase.left ≫ c.ambientBase.hom) eT) S
    (fun (I : Finset (Fin n)) (d : H₂(A) × H₂(A)) => d.1 + d.2 = δ ∧
      (d.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧ (d.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)) t
    (fun k => qrrFlowGRRMainAlong c.hcurve c.hbase c.map c.stackProj c.flatProj c.pureProj c.properProj
      E r hr L hL k (t + 1 - k) y)
    (fun I d h k m => (D I d h.1 h.2.1 h.2.2).termAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
      c.pureProj c.properProj E r hr (t + 1 - k) m (k-2-m) y) _ _ (fun z => ?_) (fun z m x => ?_)
  · exact qrrFlowGRRCover_mainPush c E r hr L hL Q.dualizing B hB eB eW _ eC _ eT w G ⟨Iso.refl _⟩
      z.val (t + 1 - z.val) y
  · exact qrrFlowGRRCover_termPush c (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) x.2.2.1 _ eX eC _ eT w
      E r hr G ⟨Iso.refl _⟩ (ι x ≫ Q.inc) (hx x) _ _ (hZ x) (t + 1 - z.val) m (z.val - 2 - m) y

end HodgeAtoms

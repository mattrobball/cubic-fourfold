module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_resolution
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_character
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.total.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.unique
import HodgeAtoms.Nodes.«def».scheme_grr.push_identity
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-! # The operators of the cover formula, computed on schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "cap(" s "," N "," l ")" => Stacks.Chow.rationalChowCap C₀
  (Stacks.Chow.gysinSystemOfInvertible C₀) s l (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ s N l)

section

variable {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)} (C T : Over B₀)
  [IsLocallyNoetherian C.left] [IsLocallyNoetherian T.left] (sC : C.left ⟶ B₀)
  [LocallyOfFiniteType sC] (eC : C.hom = sC) (sT : T.left ⟶ B₀) [LocallyOfFiniteType sT]
  (eT : T.hom = sT) (q : C.left ⟶ T.left) (w : q ≫ sT = sC)
  (hC : IsSeparatedDMFiniteType (schemeOverStack C)) (hT : IsSeparatedDMFiniteType (schemeOverStack T))
  (φ : StackOver.Hom (schemeOverStack C) M(F,n+1,β))
  (p : StackOver.Hom (schemeOverStack C) (schemeOverStack T)) (hp : p.left = schemeStackMap q)

include w hp in
/-- The pushforward of the character of the bundle at the extra marking, on schemes. -/
theorem qrrFlowGRRScheme_push_character [IsProper q] (hpr : IsProperMorphismDMStacks hC hT p)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle φ E).pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N)) (l : ℕ)
    (v : CH[schemeOverStack C]) :
    qrrFlowGRRScheme T sT eT (qrrFlowGRRPush hC hT p hpr (qrrFlowGRRCharacterAlong hC φ E r hr l v)) =
      Stacks.Chow.rationalProperChowPushforward C₀ sC sT (f := q) w
        (cap(sC, N, l) (qrrFlowGRRScheme C sC eC v)) := by
  rw [qrrFlowGRRScheme_push sC eC sT eT q w hC hT p hp hpr, qrrFlowGRRCharacterAlong_eq]
  exact congrArg _ (qrrFlowGRRScheme_character C sC eC hC _ r _ N eN l v)

private theorem scheme_change (s s' : C.left ⟶ B₀) [LocallyOfFiniteType s] [LocallyOfFiniteType s']
    (h : C.hom = s) (h' : C.hom = s') (e : 𝟙 _ ≫ s' = s) (z : CH[schemeOverStack C]) :
    qrrFlowGRRScheme C s' h' z =
      Stacks.Chow.rationalProperChowPushforward C₀ s s' (f := 𝟙 _) e (qrrFlowGRRScheme C s h z) := by
  obtain rfl : s = s' := h.symm.trans h'
  rw [SchemeGRR.rationalProperChowPushforward_id]
  rfl

include hp in
/-- Flat pullback to a family of curves, on schemes, with another form of the structure map. -/
theorem qrrFlowGRRScheme_pull_curve [Flat q] [LocallyOfFiniteType q] [PureRelativeDimension 1 q]
    (hd : Stacks.AlgebraicGeometry.RelativeDimension q 1) (hf : IsFlatMorphismDMStacks p.left)
    (hdp : IsPureRelativeDimensionDMStacks p.left 1) (y : CH[schemeOverStack T]) :
    qrrFlowGRRScheme C sC eC (qrrFlowGRRPull hC hT p hf 1 hdp y) =
      Stacks.Chow.rationalProperChowPushforward C₀ (q ≫ sT) sC (f := 𝟙 _)
        (by rw [Category.id_comp, w]) (SchemeGRR.flatPull C₀ sT q 1 hd (qrrFlowGRRScheme T sT eT y)) := by
  rw [scheme_change C (q ≫ sT) sC (eC.trans w.symm) eC (by rw [Category.id_comp, w]),
    qrrFlowGRRScheme_pull sT eT q (eC.trans w.symm) 1 hd hC hT p hp hf hdp]

private theorem line_pow (L : SheafOfModules.{1} (structureSheaf (schemeOverStack C).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack C).X.toSchPseudofunctor) L)
    (B : StackFiniteLocallyFreeModule (schemeOverStack C).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1) (eB : Nonempty (stackFiniteLocallyFree_toEtale B ≅ L))
    (N : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (e : Nonempty ((B.pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N)) (k : ℕ) (z : CH[schemeOverStack C]) :
    qrrFlowGRRScheme C sC eC ((qrrFlowGRRLineTotal hC L hL ^ k) z) =
      (SchemeGRR.lineCap C₀ sC N ^ k) (qrrFlowGRRScheme C sC eC z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ih _).trans (congrArg _ (qrrFlowGRRScheme_line C sC eC hC L hL B hB eB N e z))

include hp in
/-- The term of the dualizing class, on schemes. -/
theorem qrrFlowGRRScheme_main [IsProper q] (hpr : IsProperMorphismDMStacks hC hT p)
    (hf : IsFlatMorphismDMStacks p.left) (hdp : IsPureRelativeDimensionDMStacks p.left 1)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle φ E).pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N))
    (L : SheafOfModules.{1} (structureSheaf M(F,n+1,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor) L)
    (B : StackFiniteLocallyFreeModule (schemeOverStack C).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1) (eB : QrrFlowGRRPullbackLine φ hC hM(F,n+1,β) L B)
    (W : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} W]
    (eW : Nonempty ((B.pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ W)) (k l : ℕ)
    (y : CH[schemeOverStack T]) :
    qrrFlowGRRScheme T sT eT (qrrFlowGRRMainAlong hC hT φ p hf hdp hpr E r hr L hL k l y) =
      Stacks.Chow.rationalProperChowPushforward C₀ sC sT (f := q) w (cap(sC, N, l)
        ((SchemeGRR.lineCap C₀ sC W ^ k)
          (qrrFlowGRRScheme C sC eC (qrrFlowGRRPull hC hT p hf 1 hdp y)))) := by
  have hL' := isInvertible_rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L hL
  rw [qrrFlowGRRMainAlong_apply hC hT φ p hf hdp hpr E r hr L hL hL' k l y,
    qrrFlowGRRScheme_push_character C T sC eC sT eT q w hC hT φ p hp hpr E r hr N eN]
  exact congrArg _ (congrArg _ (line_pow C sC eC hC _ hL' B hB eB.iso W eW k _))

end

private theorem character_pullback_comp {P Q R : StackOver B₀} (hP : IsSeparatedDMFiniteType P)
    (hQ : IsSeparatedDMFiniteType Q) (hR : IsSeparatedDMFiniteType R)
    (s : P.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (g : Q.X.toSchPseudofunctor ⟶ R.X.toSchPseudofunctor) (L : StackFiniteLocallyFreeModule R.X)
    (h : ∀ x t, ((stackFiniteLocallyFree_pullback (s ≫ g) L).pullback x).rank t = 1)
    (h' : ∀ x t, ((stackFiniteLocallyFree_pullback s
      (stackFiniteLocallyFree_pullback g L)).pullback x).rank t = 1) :
    qrrFlowGRRCharacterTotal hP (stackFiniteLocallyFree_pullback (s ≫ g) L) 1 h 1 =
      qrrFlowGRRCharacterTotal hP (stackFiniteLocallyFree_pullback s
        (stackFiniteLocallyFree_pullback g L)) 1 h' 1 := by
  obtain ⟨e⟩ := qrrFlowGRRBundle_comp hP.1 hQ.1 hR.1 s g (s ≫ g) ⟨Iso.refl _⟩ L
  exact qrrFlowGRRCharacterTotal_congr hP _ _ 1 h h' ⟨e.symm⟩ 1

private theorem pow_congr {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : V →ₗ[ℚ] W) {A A' B B' : Module.End ℚ V} (hA : A = A') (hB : B = B') (a b : ℕ) (z : V) :
    P ((A ^ a) ((B ^ b) z)) = P ((A' ^ a) ((B' ^ b) z)) := by
  rw [hA, hB]

private def sheaf_pullback_comp {Q R : StackInGroupoids.{0}} {Z : Scheme.{0}}
    (u : (schemeStack Z).toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (g : Q.toSchPseudofunctor ⟶ R.toSchPseudofunctor) (L : StackFiniteLocallyFreeModule R) :
    ((stackFiniteLocallyFree_pullback u (stackFiniteLocallyFree_pullback g L)).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj ≅ ((stackFiniteLocallyFree_pullback (u ≫ g) L).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj :=
  eqToIso (by
    rw [stackFiniteLocallyFree_pullback_pullback, stackFiniteLocallyFree_pullback_pullback,
      stackFiniteLocallyFree_pullback_pullback]
    rfl)

/-- The term of the nodes of one splitting type, on schemes. -/
theorem qrrFlowGRRCover_term {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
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
    (l a b : ℕ) (y : CH[schemeOverStack c.base]) :
    qrrFlowGRRScheme c.base sT eT (D.termAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
        c.pureProj c.properProj E r hr l a b y) =
      Stacks.Chow.rationalProperChowPushforward C₀ (c.incCurve.left ≫ sX) sT (f := c.proj.left) w
        (cap(c.incCurve.left ≫ sX, N, l) ((-1 : ℚ) ^ (a + b) •
          Stacks.Chow.rationalProperChowPushforward C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
            (c.incCurve.left ≫ sX) (f := pullback.snd inc c.incCurve.left)
            (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
            ((SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₁) ^ a *
              SchemeGRR.lineCap C₀ (pullback.fst inc c.incCurve.left ≫ inc ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst inc c.incCurve.left)).obj L₂) ^ b)
              (SchemeGRR.regularGysinAlong C₀ sX inc hreg c.incCurve.left
                (qrrFlowGRRScheme c.curve (c.incCurve.left ≫ sX) eC
                  (qrrFlowGRRPull c.hcurve c.hbase c.stackProj c.flatProj 1 c.pureProj y)))))) := by
  subst h
  obtain ⟨u, sq, ⟨e₁⟩, ⟨e₂⟩⟩ := H.exists_map
  let g : StackOver.Hom (schemeOverStack c.curve) M(A,n+2,d₁+d₂) :=
    (show (schemeOverStack c.curve).toOver ⟶ M(A,n+2,d₁+d₂).toOver from c.map ≫ D.post)
  have hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g D.node) :=
    twoFibreProduct_dmFiniteType D.hU hM(A,n+2,d₁+d₂) c.hcurve D.node g
  have hf : IsProperMorphismDMStacks hZ c.hcurve (StackOver.twoFibreProductFst g D.node) :=
    isProperMorphismDMStacks_of_isClosedImmersion hZ c.hcurve _
      (isClosedImmersion_twoFibreProductFst D.node g
        ((isStackRegularClosedImmersionOfCodimension_iff _ _).1 D.regular).1)
  have eg : Nonempty ((show (schemeStack c.curve.left).toSchPseudofunctor ⟶
      M(A,n+2,d₁+d₂).X.toSchPseudofunctor from g.left) ≅
      (schemeStackMap c.incCurve.left : (schemeStack c.curve.left).toSchPseudofunctor ⟶
        (schemeStack c.ambientCurve.left).toSchPseudofunctor) ≫ c.ambientMap.left) := by
    obtain ⟨a⟩ := qrrFlowGRRPostcomp_unique j D.post c.post D.isPost c.isPost
    obtain ⟨b⟩ := c.map_post
    exact ⟨Bicategory.whiskerLeftIso (show (schemeStack c.curve.left).toSchPseudofunctor ⟶
      M(F,n+2,β).X.toSchPseudofunctor from c.map.left) a ≪≫ b⟩
  have := c.smoothCurve
  have hb := qrrFlowGRRScheme_branch D.hU hM(A,n+2,d₁+d₂) D.node D.regular c.ambientCurve c.curve sX eX
    c.hambientCurve c.hcurve c.ambientMap c.ambientMapFlat c.incCurve.left eC g eg inc hreg u sq hZ hf
    (stackFiniteLocallyFree_pullback D.left.left D.lineLeft)
    (stackFiniteLocallyFree_pullback D.right.left D.lineRight)
    (stackFiniteLocallyFree_pullback_rank D.left.left D.lineLeft 1 D.isLineLeft.rank_one)
    (stackFiniteLocallyFree_pullback_rank D.right.left D.lineRight 1 D.isLineRight.rank_one) L₁ L₂
    ⟨e₁ ≪≫ Stacks.SheafOfModules.dualSheafIso _ _ (sheaf_pullback_comp u D.left.left D.lineLeft)⟩
    ⟨e₂ ≪≫ Stacks.SheafOfModules.dualSheafIso _ _ (sheaf_pullback_comp u D.right.left D.lineRight)⟩ a b
    (qrrFlowGRRPull c.hcurve c.hbase c.stackProj c.flatProj 1 c.pureProj y)
  refine (congrArg (⇑(qrrFlowGRRScheme c.base sT eT)) (D.termAlong_apply E r hr c.hcurve c.hbase
    c.map c.stackProj c.flatProj c.pureProj c.properProj l a b g rfl hZ hf y)).trans ?_
  refine (qrrFlowGRRScheme_push_character c.curve c.base (c.incCurve.left ≫ sX) eC sT eT
    c.proj.left w c.hcurve c.hbase c.map c.stackProj c.stackProj_left c.properProj E r hr N eN l
      _).trans ?_
  rw [← hb]
  refine congrArg (fun v => Stacks.Chow.rationalProperChowPushforward C₀ (c.incCurve.left ≫ sX) sT
    (f := c.proj.left) w (cap(c.incCurve.left ≫ sX, N, l)
      (qrrFlowGRRScheme c.curve (c.incCurve.left ≫ sX) eC v))) ?_
  have hs₁ := character_pullback_comp hZ D.hU hM(A,I.card+1,d₁)
    (StackOver.twoFibreProductSnd g D.node).left D.left.left D.lineLeft
    (stackFiniteLocallyFree_pullback_rank _ D.lineLeft 1 D.isLineLeft.rank_one)
    (stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank D.left.left D.lineLeft 1 D.isLineLeft.rank_one))
  have hs₂ := character_pullback_comp hZ D.hU hM(A,Iᶜ.card+2,d₂)
    (StackOver.twoFibreProductSnd g D.node).left D.right.left D.lineRight
    (stackFiniteLocallyFree_pullback_rank _ D.lineRight 1 D.isLineRight.rank_one)
    (stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank D.right.left D.lineRight 1 D.isLineRight.rank_one))
  exact (pow_congr _ hs₁ hs₂ a b _).trans (qrrFlowGRRBranchOperator_apply ..).symm

end HodgeAtoms

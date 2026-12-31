module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_gysin
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalSheaf
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_node
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf

/-! # The operator of a node on a family of curves over a scheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- The operator of a regular closed immersion `i : N ⟶ M` with two line bundles `P₁`, `P₂` on `N`
along a map `g : C ⟶ M`: the Gysin map of `i`, then the powers `p`, `q` of the first Chern classes
of the two lines, then the pushforward to `C`. -/
def qrrFlowGRRBranchOperator {N M C : StackOver B₀} (hN : IsSeparatedDMFiniteType N)
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C) (i : StackOver.Hom N M)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left) (g : StackOver.Hom C M)
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hf : IsProperMorphismDMStacks hP hC (StackOver.twoFibreProductFst g i))
    (P₁ P₂ : StackFiniteLocallyFreeModule N.X) (h₁ : ∀ x t, (P₁.pullback x).rank t = 1)
    (h₂ : ∀ x t, (P₂.pullback x).rank t = 1) (p q : ℕ) : Module.End ℚ CH[C] :=
  let s := (StackOver.twoFibreProductSnd g i).left
  qrrFlowGRRPush hP hC (StackOver.twoFibreProductFst g i) hf ∘ₗ
    (qrrFlowGRRCharacterTotal hP (stackFiniteLocallyFree_pullback s P₁) 1
        (stackFiniteLocallyFree_pullback_rank s P₁ 1 h₁) 1 ^ p *
      qrrFlowGRRCharacterTotal hP (stackFiniteLocallyFree_pullback s P₂) 1
        (stackFiniteLocallyFree_pullback_rank s P₂ 1 h₂) 1 ^ q) ∘ₗ
    qrrFlowGRRGysin hN hM hC i g 2 hi

/-- The operator of a node applied to a class. -/
theorem qrrFlowGRRBranchOperator_apply {N M C : StackOver B₀} (hN : IsSeparatedDMFiniteType N)
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C) (i : StackOver.Hom N M)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left) (g : StackOver.Hom C M)
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hf : IsProperMorphismDMStacks hP hC (StackOver.twoFibreProductFst g i))
    (P₁ P₂ : StackFiniteLocallyFreeModule N.X) (h₁ : ∀ x t, (P₁.pullback x).rank t = 1)
    (h₂ : ∀ x t, (P₂.pullback x).rank t = 1) (p q : ℕ) (z : CH[C]) :
    qrrFlowGRRBranchOperator hN hM hC i hi g hP hf P₁ P₂ h₁ h₂ p q z =
      qrrFlowGRRPush hP hC (StackOver.twoFibreProductFst g i) hf
        ((qrrFlowGRRCharacterTotal hP
            (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left P₁) 1
            (stackFiniteLocallyFree_pullback_rank _ P₁ 1 h₁) 1 ^ p)
          ((qrrFlowGRRCharacterTotal hP
              (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left P₂) 1
              (stackFiniteLocallyFree_pullback_rank _ P₂ 1 h₂) 1 ^ q)
            (qrrFlowGRRGysin hN hM hC i g 2 hi z))) := by
  rfl

/-- A closed subscheme of a separated scheme of finite type is separated of finite type. -/
theorem qrrFlowGRRClosed_dm (Y : Over B₀) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    {W : Scheme.{0}} (f : W ⟶ Y.left) [AlgebraicGeometry.IsClosedImmersion f] (s : W ⟶ B₀)
    (hs : f ≫ Y.hom = s) : IsSeparatedDMFiniteType (schemeOverStack (Over.mk s)) := by
  subst hs
  have h1 : IsSeparated Y.hom := schemeStack_isSeparated_of_isSeparatedStack Y hY.2.1
  have h2 : LocallyOfFiniteType Y.hom := locallyOfFiniteType_of_schemeOverStack hY
  have h3 : QuasiCompact Y.hom := schemeStack_quasiCompact_of_isFiniteTypeStack Y hY.2.2
  have : IsSeparated (Over.mk (f ≫ Y.hom)).hom := inferInstanceAs (IsSeparated (f ≫ Y.hom))
  have : LocallyOfFiniteType (Over.mk (f ≫ Y.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ Y.hom))
  have : QuasiCompact (Over.mk (f ≫ Y.hom)).hom := inferInstanceAs (QuasiCompact (f ≫ Y.hom))
  exact schemeStackOver_dm_ft (Over.mk (f ≫ Y.hom))

/-- The sheaf of a line on the node pulled back to a scheme `W` over a scheme chart `Z`. -/
private theorem branch_sheaf {N : StackOver B₀} (P : StackFiniteLocallyFreeModule N.X)
    {Z W : Scheme.{0}} (f : W ⟶ Z) (u : (schemeStack Z).toSchPseudofunctor ⟶ N.X.toSchPseudofunctor)
    (L : Z.Modules) (e : Nonempty (L ≅ dualSheaf ((stackFiniteLocallyFree_pullback u P).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj)) :
    Nonempty ((Scheme.Modules.pullback f).obj L ≅ dualSheaf ((stackFiniteLocallyFree_pullback
      (schemeStackMap f) (stackFiniteLocallyFree_pullback u P)).pullback ⟨W, ⟨⟨𝟙 W⟩⟩⟩).obj) := by
  obtain ⟨e⟩ := e
  obtain ⟨b⟩ := qrrFlowGRRSchemeBundle_pull f (stackFiniteLocallyFree_pullback u P)
  exact ⟨(Scheme.Modules.pullback f).mapIso e ≪≫
    Stacks.FundamentalGroup.pullbackDualSheafIso f _ (qrrFlowGRRSchemeBundle_free _) ≪≫
    Stacks.SheafOfModules.dualSheafIso _ _ b.symm⟩

/-- Powers of the first Chern class of a line on the node, on a class pushed forward from a scheme
`W` over a scheme chart `Z` of the node. -/
private theorem branch_power {N Q : StackOver B₀} (hQ : IsSeparatedDMFiniteType Q) (W : Over B₀)
    [IsLocallyNoetherian W.left] [LocallyOfFiniteType W.hom]
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) (τ : StackOver.Hom (schemeOverStack W) Q)
    (hτ : IsProperMorphismDMStacks hW hQ τ)
    (s : Q.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor) {Z : Scheme.{0}}
    (u : (schemeStack Z).toSchPseudofunctor ⟶ N.X.toSchPseudofunctor) (f : W.left ⟶ Z)
    (σ : Nonempty (((show (schemeStack W.left).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor from
      τ.left) ≫ s) ≅ (schemeStackMap f : (schemeStack W.left).toSchPseudofunctor ⟶
        (schemeStack Z).toSchPseudofunctor) ≫ u)) (hN : IsSeparatedDMFiniteType N)
    (P : StackFiniteLocallyFreeModule N.X) (h : ∀ x t, (P.pullback x).rank t = 1) (L : Z.Modules)
    [IsFiniteLocallyFreeOfRank.{0, 0, 0} ((Scheme.Modules.pullback f).obj L) 1]
    [IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback f).obj L)]
    (e : Nonempty (L ≅ dualSheaf ((stackFiniteLocallyFree_pullback u P).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj)) (n : ℕ) (x : CH[schemeOverStack W]) :
    ∃ y : CH[schemeOverStack W], (qrrFlowGRRCharacterTotal hQ (stackFiniteLocallyFree_pullback s P)
        1 (stackFiniteLocallyFree_pullback_rank s P 1 h) 1 ^ n) (qrrFlowGRRPush hW hQ τ hτ x) =
        qrrFlowGRRPush hW hQ τ hτ y ∧
      qrrFlowGRRScheme W W.hom rfl y = (-1 : ℚ) ^ n • (SchemeGRR.lineCap C₀ W.hom
        ((Scheme.Modules.pullback f).obj L) ^ n) (qrrFlowGRRScheme W W.hom rfl x) := by
  refine ⟨_, (qrrFlowGRRPush_character_pow hW hQ τ hτ _ 1 _ 1 n x).symm, ?_⟩
  let P' : StackFiniteLocallyFreeModule (schemeOverStack W).X :=
    stackFiniteLocallyFree_pullback (schemeStackMap f) (stackFiniteLocallyFree_pullback u P)
  have hP' : ∀ x t, (P'.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank _ _ 1 (stackFiniteLocallyFree_pullback_rank u P 1 h)
  have c : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback τ.left
      (stackFiniteLocallyFree_pullback s P)) ≅ stackFiniteLocallyFree_toEtale P') := by
    have hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    obtain ⟨a⟩ := qrrFlowGRRBundle_comp hW.1 hQ.1 hN.1 τ.left s _ σ P
    obtain ⟨b⟩ := qrrFlowGRRBundle_comp hW.1 hZ hN.1 (schemeStackMap f) u _ ⟨Iso.refl _⟩ P
    exact ⟨a ≪≫ b.symm⟩
  rw [qrrFlowGRRCharacterTotal_congr hW _ P' 1 _ hP' c 1]
  exact qrrFlowGRRScheme_tangent W W.hom rfl hW P' hP' _ (branch_sheaf P f u L e) n x

/-- Over a scheme `C` with a map `k` to a flat scheme chart `X` of `M`, on which `i` becomes the
closed immersion `inc : Z ⟶ X`, the operator of a node is computed on schemes, with the duals `L₁`,
`L₂` of the two lines. -/
theorem qrrFlowGRRScheme_branch {N M : StackOver B₀} (hN : IsSeparatedDMFiniteType N)
    (hM : IsSeparatedDMFiniteType M) (i : StackOver.Hom N M)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left) (X C : Over B₀)
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian C.left] (sX : X.left ⟶ B₀)
    [LocallyOfFiniteType sX] [Smooth X.hom] (eX : X.hom = sX)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hC : IsSeparatedDMFiniteType (schemeOverStack C))
    (a : StackOver.Hom (schemeOverStack X) M) (ha : IsFlatMorphismDMStacks a.left)
    (k : C.left ⟶ X.left) [LocallyOfFiniteType k] (eC : C.hom = k ≫ sX)
    (g : StackOver.Hom (schemeOverStack C) M)
    (eg : Nonempty ((show (schemeStack C.left).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
      g.left) ≅ (schemeStackMap k : (schemeStack C.left).toSchPseudofunctor ⟶
        (schemeStack X.left).toSchPseudofunctor) ≫ a.left))
    {Z : Scheme.{0}} (inc : Z ⟶ X.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (hreg : IsRegularClosedImmersionOfCodim inc 2)
    (u : (schemeStack Z).toSchPseudofunctor ⟶ N.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) i.left a.left)
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hf : IsProperMorphismDMStacks hP hC (StackOver.twoFibreProductFst g i))
    (P₁ P₂ : StackFiniteLocallyFreeModule N.X) (h₁ : ∀ x t, (P₁.pullback x).rank t = 1)
    (h₂ : ∀ x t, (P₂.pullback x).rank t = 1) (L₁ L₂ : Z.Modules)
    [IsFiniteLocallyFreeOfRank.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₁) 1]
    [IsFiniteLocallyFreeOfRank.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₂) 1]
    [IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₁)]
    [IsFiniteLocallyFree.{0, 0, 0} ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₂)]
    (e₁ : Nonempty (L₁ ≅ dualSheaf ((stackFiniteLocallyFree_pullback u P₁).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj))
    (e₂ : Nonempty (L₂ ≅ dualSheaf ((stackFiniteLocallyFree_pullback u P₂).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj)) (p q : ℕ) (z : CH[schemeOverStack C]) :
    qrrFlowGRRScheme C (k ≫ sX) eC
        (qrrFlowGRRBranchOperator hN hM hC i hi g hP hf P₁ P₂ h₁ h₂ p q z) =
      (-1 : ℚ) ^ (p + q) • Stacks.Chow.rationalProperChowPushforward C₀
        (pullback.fst inc k ≫ inc ≫ sX) (k ≫ sX) (f := pullback.snd inc k)
        (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
        ((SchemeGRR.lineCap C₀ (pullback.fst inc k ≫ inc ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₁) ^ p *
          SchemeGRR.lineCap C₀ (pullback.fst inc k ≫ inc ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₂) ^ q)
          (SchemeGRR.regularGysinAlong C₀ sX inc hreg k
            (qrrFlowGRRScheme C (k ≫ sX) eC z))) := by
  let W : Over B₀ := Over.mk (pullback.fst inc k ≫ inc ≫ sX)
  have w : pullback.snd inc k ≫ C.hom = pullback.fst inc k ≫ inc ≫ sX := by
    rw [eC, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hWn : IsLocallyNoetherian W.left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd inc k)
  have hWf : LocallyOfFiniteType W.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst inc k ≫ inc ≫ sX))
  have hW : IsSeparatedDMFiniteType (schemeOverStack W) :=
    qrrFlowGRRClosed_dm C hC (pullback.snd inc k) _ w
  obtain ⟨τ, hτ, ⟨τ₁⟩, ⟨τ₂⟩, H⟩ := qrrFlowGRRScheme_gysin hN hM i 2 hi X C sX eX hX hC a ha k eC g
    eg inc hreg u sq hW hP
  obtain ⟨v, hv, hv'⟩ := H z
  let s := (StackOver.twoFibreProductSnd g i).left
  let r : StackOver.Hom (schemeOverStack W) (schemeOverStack C) :=
    schemeOverStackMap (Over.homMk (pullback.snd inc k) w : W ⟶ C)
  have hr : r.left = schemeStackMap (pullback.snd inc k) := schemeOverStackMap_left _
  have hrp : IsProperMorphismDMStacks hW hC r :=
    isProperMorphismDMStacks_of_isClosedImmersion hW hC r
      (by rw [hr]; exact schemeStackMap_isClosedImmersion (pullback.snd inc k))
  obtain ⟨y₂, hy₂, hy₂'⟩ := branch_power hP W hW τ hτ s u (pullback.fst inc k) ⟨τ₂⟩ hN P₂ h₂ L₂ e₂ q v
  obtain ⟨y₁, hy₁, hy₁'⟩ := branch_power hP W hW τ hτ s u (pullback.fst inc k) ⟨τ₂⟩ hN P₁ h₁ L₁ e₁ p y₂
  have e : qrrFlowGRRBranchOperator hN hM hC i hi g hP hf P₁ P₂ h₁ h₂ p q z =
      qrrFlowGRRPush hW hC r hrp y₁ := by
    rw [qrrFlowGRRPush_comp_iso hW hP hC τ (StackOver.twoFibreProductFst g i) r
      ⟨τ₁ ≪≫ eqToIso hr.symm⟩ hτ hf hrp, ← hy₁, ← hy₂, hv]
    rfl
  rw [e, qrrFlowGRRScheme_push (X := W) (Z := C) W.hom rfl (k ≫ sX) eC (pullback.snd inc k)
    (by rw [← eC, w]; rfl) hW hC r hr hrp, hy₁', hy₂', map_smul, map_smul, map_smul, smul_smul,
    pow_add, mul_apply_eq_comp]
  exact congrArg (fun x => ((-1 : ℚ) ^ p * (-1) ^ q) • Stacks.Chow.rationalProperChowPushforward C₀
    (pullback.fst inc k ≫ inc ≫ sX) (k ≫ sX) (f := pullback.snd inc k) _
      ((SchemeGRR.lineCap C₀ (pullback.fst inc k ≫ inc ≫ sX)
        ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₁) ^ p)
        ((SchemeGRR.lineCap C₀ (pullback.fst inc k ≫ inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst inc k)).obj L₂) ^ q) x))) hv'

end HodgeAtoms

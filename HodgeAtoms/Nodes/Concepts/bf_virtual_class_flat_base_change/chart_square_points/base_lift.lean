module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cartesian_square_pullback_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For any pullback square of schemes `IsPullback uP uU r₁ j`, the strict pairing of `uP` and
`uU` into the 2-fibre product of `r₁` and `j` is representable étale. -/
theorem schemeStackPullbackPair_isRepresentableEtale
    {U_B P₁ U P : Scheme.{u}} (uP : U_B ⟶ P₁) (uU : U_B ⟶ U)
    (r₁ : P₁ ⟶ P) (j : U ⟶ P) (hpb : IsPullback uP uU r₁ j)
    (hcond : (HodgeAtoms.schemeStackMap uP).vcomp (HodgeAtoms.schemeStackMap r₁) =
      (HodgeAtoms.schemeStackMap uU).vcomp (HodgeAtoms.schemeStackMap j)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackPullbackPair
        (f := HodgeAtoms.schemeStackMap r₁) (g := HodgeAtoms.schemeStackMap j)
        (HodgeAtoms.schemeStackMap uP) (HodgeAtoms.schemeStackMap uU) hcond) := by
  let r10 : (schemeStack P₁).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r₁
  let emb0 : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap j
  let uP0 : (schemeStack U_B).toSchPseudofunctor ⟶ (schemeStack P₁).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap uP
  let uU0 : (schemeStack U_B).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap uU
  let sPair0 : (schemeStack U_B).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 :=
    HodgeAtoms.schemeStackPullbackPair (f := r10) (g := emb0) uP0 uU0 hcond
  have hpairFst : sPair0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0 = uP0 :=
    HodgeAtoms.schemeStackPullbackPair_fst (f := r10) (g := emb0) uP0 uU0 hcond
  have hpairSnd : sPair0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r10 emb0 = uU0 :=
    HodgeAtoms.schemeStackPullbackPair_snd (f := r10) (g := emb0) uP0 uU0 hcond
  let lFst : (schemeStack (Limits.pullback r₁ j)).toSchPseudofunctor ⟶
      (schemeStack P₁).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (Limits.pullback.fst r₁ j)
  let lSnd : (schemeStack (Limits.pullback r₁ j)).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (Limits.pullback.snd r₁ j)
  have hcondLim : lFst.vcomp r10 = lSnd.vcomp emb0 := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, ← HodgeAtoms.Stack.schemeStackMap_comp_eq]
    exact congrArg HodgeAtoms.schemeStackMap Limits.pullback.condition
  let sPairLim : StackInGroupoids.Hom (schemeStack (Limits.pullback r₁ j))
      (twoFibreProductStack r10 emb0) :=
    HodgeAtoms.schemeStackPullbackPair (f := r10) (g := emb0) lFst lSnd hcondLim
  have hsPairLim : IsRepresentableWith (HoldsViaSome @Etale) sPairLim :=
    HodgeAtoms.Stack.isRepresentableEtale_of_isFiberwiseEquiv _
      (HodgeAtoms.Stack.schemeStackPullbackPair_isFiberwiseEquiv r₁ j)
  let eU : U_B ≅ Limits.pullback r₁ j := hpb.isoPullback
  let eU0 : (schemeStack U_B).toSchPseudofunctor ⟶
      (schemeStack (Limits.pullback r₁ j)).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap eU.hom
  have heU_et : IsRepresentableWith (HoldsViaSome @Etale) eU0 :=
    schemeStackMap_representableEtale eU.hom
  let sPairLim0 : (schemeStack (Limits.pullback r₁ j)).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 := sPairLim
  have hcomp_et : IsRepresentableWith (HoldsViaSome @Etale) (eU0 ≫ sPairLim0) :=
    HodgeAtoms.Stack.compositionRepresentableEtale eU0 sPairLim0 heU_et hsPairLim
  let efst : (eU0 ≫ sPairLim0) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0 ≅
      sPair0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0 :=
    α_ eU0 sPairLim0 _ ≪≫
      Bicategory.whiskerLeftIso eU0 (eqToIso (HodgeAtoms.schemeStackPullbackPair_fst
        (f := r10) (g := emb0) lFst lSnd hcondLim)) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq eU.hom (Limits.pullback.fst r₁ j)).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.isoPullback_hom_fst) ≪≫
      eqToIso hpairFst.symm
  let esnd : (eU0 ≫ sPairLim0) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r10 emb0 ≅
      sPair0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r10 emb0 :=
    α_ eU0 sPairLim0 _ ≪≫
      Bicategory.whiskerLeftIso eU0 (eqToIso (HodgeAtoms.schemeStackPullbackPair_snd
        (f := r10) (g := emb0) lFst lSnd hcondLim)) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq eU.hom (Limits.pullback.snd r₁ j)).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.isoPullback_hom_snd) ≪≫
      eqToIso hpairSnd.symm
  have hws : efst.hom ▷ r10 ≫ (α_ _ _ _).hom ≫
        sPair0 ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} r10 emb0).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ (eU0 ≫ sPairLim0) ◁
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} r10 emb0).hom ≫ (α_ _ _ _).inv ≫
        esnd.hom ▷ emb0 := by
    ext b w
    exact Discrete.hom_eq
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} r10 emb0 efst esnd hws) hcomp_et

/-- Given an embedding chart `W` of `p : X ⟶ B`, a flat ambient chart `P₁` over `W.P` with an
étale map `aP : h_{P₁} ⟶ W.P ×_B B'` whose first projection is identified with `r₁ : P₁ ⟶ W.P`,
and a scheme pullback square `IsPullback uP uU r₁ W.i`, the canonical lift from the stack of
`U_B` to `X ×_B B'` built from `W.overTarget`, the pullback commutativity, and `aP` is
representable étale. -/
theorem isRepresentableEtale_flatBaseChangeLift
    {X B B' : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (i : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (W : RelativeConeEmbeddingChart p)
    {P₁ U_B : Scheme.{u}} (r₁ : P₁ ⟶ W.P)
    (uP : U_B ⟶ P₁) (uU : U_B ⟶ W.U) (hpb : IsPullback uP uU r₁ W.i)
    (aP : (schemeStack P₁).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor) i)
    (haPet : IsRepresentableWith (HoldsViaSome @Etale) aP)
    (eFst : aP ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor) i ≅
      (HodgeAtoms.schemeStackMap r₁ :
        (schemeStack P₁).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor)) :
    let uP0 : (schemeStack U_B).toSchPseudofunctor ⟶ (schemeStack P₁).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap uP
    let uU0 : (schemeStack U_B).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap uU
    let src0 : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
    let tgt0 : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
    let emb0 : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap W.i
    let r10 : (schemeStack P₁).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap r₁
    let tgt₁ : (schemeStack P₁).toSchPseudofunctor ⟶ B'.toSchPseudofunctor :=
      aP ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tgt0 i
    let overW : emb0 ≫ tgt0 ≅ src0 ≫ p :=
      Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) tgt0 ≪≫ W.overTarget
    let c₂Base : tgt₁ ≫ i ≅ r10 ≫ tgt0 :=
      (chartSquareIso tgt0 i aP).symm ≪≫ Bicategory.whiskerRightIso eFst tgt0
    let hcompUB : uP0 ≫ r10 ≅ uU0 ≫ emb0 :=
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq uP r₁).symm ≪≫
        eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
        eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq uU W.i)
    let ψUB : (uU0 ≫ src0) ≫ p ≅ (uP0 ≫ tgt₁) ≫ i :=
      α_ uU0 src0 p ≪≫
        Bicategory.whiskerLeftIso uU0 overW.symm ≪≫
        (α_ uU0 emb0 tgt0).symm ≪≫
        Bicategory.whiskerRightIso hcompUB.symm tgt0 ≪≫
        α_ uP0 r10 tgt0 ≪≫
        Bicategory.whiskerLeftIso uP0 c₂Base.symm ≪≫
        (α_ uP0 tgt₁ i).symm
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i (uU0 ≫ src0) (uP0 ≫ tgt₁) ψUB) := by
  intro uP0 uU0 src0 tgt0 emb0 r10 tgt₁ overW c₂Base hcompUB ψUB
  let pW : (schemeStack W.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor := emb0 ≫ tgt0
  let ach : (schemeStack P₁).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i tgt0 :=
    aP ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} tgt0 i
  have hswapTarget : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} tgt0 i) :=
    HodgeAtoms.Stack.isRepresentableWith_swap_twoFiberProduct tgt0 i (fun _ => inferInstance)
  have hach : IsRepresentableWith (HoldsViaSome @Etale) ach :=
    HodgeAtoms.Stack.compositionRepresentableEtale aP
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} tgt0 i) haPet hswapTarget
  let hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i tgt0 ≅ r10 :=
    Bicategory.associator aP (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} tgt0 i)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i tgt0) ≪≫
      Bicategory.whiskerLeftIso aP
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} tgt0 i) ≪≫ eFst
  let mFstArg : TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 ⟶ B'.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0 ≫
      (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i tgt0)
  let mSndArg : TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 ⟶
      (schemeStack W.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r10 emb0
  let mCell := liftMCell emb0 ach hg
  let m : TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i pW mFstArg mSndArg mCell
  have hm_et : IsRepresentableWith (HoldsViaSome @Etale) m := by
    obtain ⟨m₀, hm₀, hm₀_et, -, -⟩ :=
      HodgeAtoms.Stack.repEtale_twoFiberProduct_lift
        (f := i) (v := tgt0) (g := r10) emb0 ach hach hg B'.isGroupoid
        (schemeStack W.U).isGroupoid
    have hmeq : m₀ = m := hm₀.trans (liftM_eq_liftCell emb0 ach hg)
    rwa [← hmeq]
  have hcond : uP0.vcomp r10 = uU0.vcomp emb0 := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, ← HodgeAtoms.Stack.schemeStackMap_comp_eq]
    exact congrArg HodgeAtoms.schemeStackMap hpb.w
  let sPair0 : (schemeStack U_B).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} r10 emb0 :=
    HodgeAtoms.schemeStackPullbackPair (f := r10) (g := emb0) uP0 uU0 hcond
  have hpairFst : sPair0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0 = uP0 :=
    HodgeAtoms.schemeStackPullbackPair_fst (f := r10) (g := emb0) uP0 uU0 hcond
  have hpairSnd : sPair0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r10 emb0 = uU0 :=
    HodgeAtoms.schemeStackPullbackPair_snd (f := r10) (g := emb0) uP0 uU0 hcond
  have hsPair : IsRepresentableWith (HoldsViaSome @Etale) sPair0 :=
    schemeStackPullbackPair_isRepresentableEtale uP uU r₁ W.i hpb hcond
  let m' : (schemeStack U_B).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW :=
    sPair0 ≫ m
  have hm'_et : IsRepresentableWith (HoldsViaSome @Etale) m' :=
    HodgeAtoms.Stack.compositionRepresentableEtale sPair0 m hsPair hm_et
  let L0Fst : TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW ⟶ B'.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i pW
  let L0Snd : TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW ≫ src0
  let L0Cell : L0Fst ≫ i ≅ L0Snd ≫ p :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} i pW ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW) overW ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW) src0 p).symm
  let L0 : TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i p :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i p L0Fst L0Snd L0Cell
  have hcart0 :=
    HodgeAtoms.Stack.twoFibreProduct_changeOfBase_isTwoCartesian i pW p src0 overW
  have hL0et : IsRepresentableWith (HoldsViaSome @Etale) L0 :=
    HodgeAtoms.Stack.cartesianSquare_pullback_representableEtale
      (A := twoFibreProductStack i pW) (B := twoFibreProductStack i p)
      (C := schemeStack W.U) (D := X)
      (top := L0)
      (left := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW)
      (right := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i p)
      (bottom := src0) hcart0 W.etale
  let L : TauCeti.Stack.twoFiberProduct.{u + 1, u} i pW ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p i :=
    L0 ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p
  have hswapIP : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p) :=
    HodgeAtoms.Stack.isRepresentableWith_swap_twoFiberProduct i p (fun _ => inferInstance)
  have hLet : IsRepresentableWith (HoldsViaSome @Etale) L :=
    HodgeAtoms.Stack.compositionRepresentableEtale L0
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p) hL0et hswapIP
  let φOld : (schemeStack U_B).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p i :=
    m' ≫ L
  have hφOld_et : IsRepresentableWith (HoldsViaSome @Etale) φOld :=
    HodgeAtoms.Stack.compositionRepresentableEtale m' L hm'_et hLet
  let φNew : (schemeStack U_B).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p i :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i (uU0 ≫ src0) (uP0 ≫ tgt₁) ψUB
  let hmSnd : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW ≅ mSndArg :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} i pW mFstArg mSndArg mCell
  let hmFst : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i pW ≅ mFstArg :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} i pW mFstArg mSndArg mCell
  let e₁ : φOld ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i ≅
      φNew ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i :=
    α_ m' L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i) ≪≫
      Bicategory.whiskerLeftIso m'
        (α_ L0 (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i) ≪≫
          Bicategory.whiskerLeftIso L0 (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} i p) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} i p L0Fst L0Snd L0Cell) ≪≫
      (α_ m' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW) src0).symm ≪≫
      Bicategory.whiskerRightIso
        (α_ sPair0 m (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pW) ≪≫
          Bicategory.whiskerLeftIso sPair0 hmSnd ≪≫ eqToIso hpairSnd) src0 ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p i (uU0 ≫ src0) (uP0 ≫ tgt₁) ψUB).symm
  let e₂ : φOld ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i ≅
      φNew ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i :=
    α_ m' L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i) ≪≫
      Bicategory.whiskerLeftIso m'
        (α_ L0 (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i) ≪≫
          Bicategory.whiskerLeftIso L0 (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} i p) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} i p L0Fst L0Snd L0Cell) ≪≫
      α_ sPair0 m (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i pW) ≪≫
      Bicategory.whiskerLeftIso sPair0 hmFst ≪≫
      (α_ sPair0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r10 emb0)
          (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i tgt0)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hpairFst)
        (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i tgt0) ≪≫
      Bicategory.whiskerLeftIso uP0
        (α_ aP (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} tgt0 i)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i tgt0) ≪≫
          Bicategory.whiskerLeftIso aP
            (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} tgt0 i)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p i (uU0 ≫ src0) (uP0 ≫ tgt₁) ψUB).symm
  have hLiftFst : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β a b e).hom.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ _ _ _ => rfl
  have hLiftFstInv : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β a b e).inv.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ _ _ _ => rfl
  have hLiftSnd : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β a b e).hom.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ _ _ _ => rfl
  have hLiftSndInv : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β a b e).inv.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ _ _ _ => rfl
  have hSwapFst : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj t),
      ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} α β).hom.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ => rfl
  have hSwapSnd : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj t),
      ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β).hom.as.app t).toNatTrans.app k =
        𝟙 _ := fun _ _ _ _ => rfl
  have hCompTwoSwapInv : ∀ {F G H K M : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (f : K ⟶ M) (g : M ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      (((f ≫ (g ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β)).app t).toFunctor.obj k).iso.inv =
        ((g.app t).toFunctor.obj ((f.app t).toFunctor.obj k)).iso.hom := fun _ _ _ _ _ _ => rfl
  have hCompSwapHom : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (f : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      (((f ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β).app t).toFunctor.obj k).iso.hom =
        ((f.app t).toFunctor.obj k).iso.inv := fun _ _ _ _ _ => rfl
  have hLiftObjIsoHom : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e).app t).toFunctor.obj k).iso.hom =
        (e.hom.as.app t).toNatTrans.app k := fun _ _ _ _ _ _ _ => rfl
  have hLiftObjIsoInv : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e).app t).toFunctor.obj k).iso.inv =
        (e.inv.as.app t).toNatTrans.app k := fun _ _ _ _ _ _ _ => rfl
  have hModComp : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ f₃ : F ⟶ G} (η : f₁ ⟶ f₂) (θ : f₂ ⟶ f₃)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      ((η ≫ θ).as.app t).toNatTrans.app k =
        (η.as.app t).toNatTrans.app k ≫ (θ.as.app t).toNatTrans.app k := by
    intro _ _ _ _ _ η θ t k
    rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
  have hModWl : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) {g₁ g₂ : G ⟶ H} (η : g₁ ⟶ g₂)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      ((f ◁ η).as.app t).toNatTrans.app k =
        (η.as.app t).toNatTrans.app ((f.app t).toFunctor.obj k) := by
    intro _ _ _ f _ _ η t k
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app]
  have hModWr : ∀ {F G H : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (η : f₁ ⟶ f₂) (g : G ⟶ H)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      ((η ▷ g).as.app t).toNatTrans.app k =
        (g.app t).toFunctor.map ((η.as.app t).toNatTrans.app k) := by
    intro _ _ _ _ _ η g t k
    rw [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app]
  have hAssocHomL : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
      {l : F ⟶ K} (η : f ≫ (g ≫ h) ⟶ l) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      (((α_ f g h).hom ≫ η).as.app t).toNatTrans.app k = (η.as.app t).toNatTrans.app k := by
    intro _ _ _ _ f g h _ η t k
    rw [hModComp, Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    exact Category.id_comp _
  have hAssocInvL : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
      {l : F ⟶ K} (η : (f ≫ g) ≫ h ⟶ l) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      (((α_ f g h).inv ≫ η).as.app t).toNatTrans.app k = (η.as.app t).toNatTrans.app k := by
    intro _ _ _ _ f g h _ η t k
    rw [hModComp, Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app]
    exact Category.id_comp _
  have hAssocInvR : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
      {l : F ⟶ K} (η : l ⟶ f ≫ (g ≫ h)) (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj t),
      ((η ≫ (α_ f g h).inv).as.app t).toNatTrans.app k = (η.as.app t).toNatTrans.app k := by
    intro _ _ _ _ f g h _ η t k
    rw [hModComp, Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app]
    exact Category.comp_id _
  have hLiftFstInvR : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) {c : K ⟶ F} (η : c ⟶ a)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((η ≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β a b e).inv).as.app t).toNatTrans.app k =
        (η.as.app t).toNatTrans.app k := by
    intro _ _ _ _ α β a b e _ η t k
    rw [hModComp, hLiftFstInv]
    exact Category.comp_id _
  have hLiftSndInvR : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) {c : K ⟶ G} (η : c ⟶ b)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((η ≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β a b e).inv).as.app t).toNatTrans.app k =
        (η.as.app t).toNatTrans.app k := by
    intro _ _ _ _ α β a b e _ η t k
    rw [hModComp, hLiftSndInv]
    exact Category.comp_id _
  have hChartSqInv : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (a : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
      (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj t),
      ((chartSquareIso α β a).inv.as.app t).toNatTrans.app k =
        ((a.app t).toFunctor.obj k).iso.inv := by
    intro F G H K α β a t k
    rcases t with ⟨t⟩
    have hhom := chartSquareIso_hom_app α β a ⟨t⟩ k
    have hhi : ((chartSquareIso α β a).hom.as.app ⟨t⟩).toNatTrans.app k ≫
        ((chartSquareIso α β a).inv.as.app ⟨t⟩).toNatTrans.app k = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨t⟩).toNatTrans.app k) (chartSquareIso α β a).hom_inv_id
    rw [hhom] at hhi
    have h := congrArg (fun x => ((a.app ⟨t⟩).toFunctor.obj k).iso.inv ≫ x) hhi
    dsimp only at h
    erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] at h
    exact h
  have he₁_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U_B).toSchPseudofunctor.obj b),
      (e₁.hom.as.app b).toNatTrans.app w = 𝟙 _ := by
    intro b w
    have hpS : ((eqToIso hpairSnd).hom.as.app b).toNatTrans.app w =
        𝟙 ((uU0.app b).toFunctor.obj w) := Discrete.hom_eq
    simp only [e₁, hmSnd, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    rw [hAssocHomL, hModComp, hModWl, hAssocHomL, hModComp, hModWl, hSwapFst, hLiftSnd,
      hAssocInvL, hLiftFstInvR, hModWr, hAssocHomL, hModComp, hModWl, hLiftSnd, hpS]
    erw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id]
    rfl
  have he₂_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U_B).toSchPseudofunctor.obj b),
      (e₂.hom.as.app b).toNatTrans.app w = 𝟙 _ := by
    intro b w
    have hpF : ((eqToIso hpairFst).hom.as.app b).toNatTrans.app w =
        𝟙 ((uP0.app b).toFunctor.obj w) := Discrete.hom_eq
    simp only [e₂, hmFst, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    rw [hAssocHomL, hModComp, hModWl, hAssocHomL, hModComp, hModWl, hSwapSnd, hLiftFst,
      hAssocHomL, hModComp, hModWl, hLiftFst, hAssocInvL, hModComp, hModWr, hpF,
      hLiftSndInvR, hModWl, hAssocHomL, hModWl, hSwapFst]
    erw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp]
    rfl
  have hw : e₁.hom ▷ p ≫ (α_ φNew (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i) p).hom ≫
        φNew ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p i).hom ≫
        (α_ φNew (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i) i).inv =
      (α_ φOld (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i) p).hom ≫
        φOld ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p i).hom ≫
        (α_ φOld (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p i) i).inv ≫ e₂.hom ▷ i := by
    ext b w
    rcases b with ⟨b⟩
    rw [hModComp, hModWr, hAssocHomL, hAssocInvR, hModWl,
      hAssocHomL, hModComp, hModWl, hAssocInvL, hModWr,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    have hmap₁ : (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app w) = 𝟙 _ := by
      rw [he₁_app]; exact CategoryTheory.Functor.map_id _ _
    have hmap₂ : (i.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app w) = 𝟙 _ := by
      rw [he₂_app]; exact CategoryTheory.Functor.map_id _ _
    rw [hmap₁, hmap₂]
    erw [Category.id_comp, Category.comp_id]
    suffices hinv : ((φNew.app ⟨b⟩).toFunctor.obj w).iso.inv =
        ((φOld.app ⟨b⟩).toFunctor.obj w).iso.inv by
      have h1 : ((φNew.app ⟨b⟩).toFunctor.obj w).iso.hom =
          ((φNew.app ⟨b⟩).toFunctor.obj w).iso.hom ≫
            (((φOld.app ⟨b⟩).toFunctor.obj w).iso.inv ≫ ((φOld.app ⟨b⟩).toFunctor.obj w).iso.hom) := by
        erw [Iso.inv_hom_id, Category.comp_id]
      rw [h1, ← hinv]
      erw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hOldInv : ((φOld.app ⟨b⟩).toFunctor.obj w).iso.inv =
        (((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv ≫
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w) ≫
              ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom)) ≫
        (overW.hom.as.app ⟨b⟩).toNatTrans.app ((uU0.app ⟨b⟩).toFunctor.obj w) := by
      have hm_iso : ((m.app ⟨b⟩).toFunctor.obj ((sPair0.app ⟨b⟩).toFunctor.obj w)).iso.hom =
          ((ach.app ⟨b⟩).toFunctor.obj ((sPair0.app ⟨b⟩).toFunctor.obj w).fst).iso.hom ≫
            (tgt0.app ⟨b⟩).toFunctor.map
              ((hg.hom.as.app ⟨b⟩).toNatTrans.app ((sPair0.app ⟨b⟩).toFunctor.obj w).fst ≫
                ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom) := by
        dsimp only [m, mCell]
        rw [hLiftObjIsoHom]
        exact liftMCell_hom_app emb0 ach hg ⟨b⟩ ((sPair0.app ⟨b⟩).toFunctor.obj w)
      have hL0_iso : ((φOld.app ⟨b⟩).toFunctor.obj w).iso.inv =
          ((m.app ⟨b⟩).toFunctor.obj ((sPair0.app ⟨b⟩).toFunctor.obj w)).iso.hom ≫
          (overW.hom.as.app ⟨b⟩).toNatTrans.app ((sPair0.app ⟨b⟩).toFunctor.obj w).snd := by
        dsimp only [φOld, L, m', L0]
        rw [hCompTwoSwapInv, hLiftObjIsoHom]
        simp only [L0Cell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          hAssocInvR, hModComp, hModWl,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        rfl
      have hhg : (hg.hom.as.app ⟨b⟩).toNatTrans.app ((sPair0.app ⟨b⟩).toFunctor.obj w).fst =
          (eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w) := by
        simp only [hg, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, hAssocHomL,
          hModComp, hModWl, hSwapSnd]
        erw [Category.id_comp]
        rfl
      have hach_iso : ((ach.app ⟨b⟩).toFunctor.obj ((sPair0.app ⟨b⟩).toFunctor.obj w).fst).iso.hom =
          ((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv :=
        hCompSwapHom tgt0 i aP ⟨b⟩ ((sPair0.app ⟨b⟩).toFunctor.obj w).fst
      rw [hL0_iso, hm_iso, hhg, hach_iso]
      rfl
    have hNewInv : ((φNew.app ⟨b⟩).toFunctor.obj w).iso.inv =
        (((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv ≫
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w))) ≫
          (tgt0.app ⟨b⟩).toFunctor.map ((hcompUB.hom.as.app ⟨b⟩).toNatTrans.app w) ≫
          (overW.hom.as.app ⟨b⟩).toNatTrans.app ((uU0.app ⟨b⟩).toFunctor.obj w) := by
      have hc2 : (c₂Base.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w) =
          ((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv ≫
            (tgt0.app ⟨b⟩).toFunctor.map
              ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w)) := by
        simp only [c₂Base, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
          hModComp, hModWr, hChartSqInv]
        rfl
      dsimp only [φNew]
      rw [hLiftObjIsoInv]
      simp only [ψUB, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
        Bicategory.whiskerRightIso_inv, hAssocHomL, hAssocInvL, hAssocInvR, hModComp,
        hModWl, hModWr, hc2, Category.assoc]
      exact Category.assoc _ _ _
    have hmid :
        (((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv ≫
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w))) ≫
          (tgt0.app ⟨b⟩).toFunctor.map ((hcompUB.hom.as.app ⟨b⟩).toNatTrans.app w) ≫
          (overW.hom.as.app ⟨b⟩).toNatTrans.app ((uU0.app ⟨b⟩).toFunctor.obj w) =
        (((aP.app ⟨b⟩).toFunctor.obj ((uP0.app ⟨b⟩).toFunctor.obj w)).iso.inv ≫
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w) ≫
              ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom)) ≫
          (overW.hom.as.app ⟨b⟩).toNatTrans.app ((uU0.app ⟨b⟩).toFunctor.obj w) := by
      have hdisc : (hcompUB.hom.as.app ⟨b⟩).toNatTrans.app w =
          ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom := Discrete.hom_eq
      have hmc :
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w) ≫
              ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom) =
          (tgt0.app ⟨b⟩).toFunctor.map
            ((eFst.hom.as.app ⟨b⟩).toNatTrans.app ((uP0.app ⟨b⟩).toFunctor.obj w)) ≫
          (tgt0.app ⟨b⟩).toFunctor.map ((sPair0.app ⟨b⟩).toFunctor.obj w).iso.hom :=
        CategoryTheory.Functor.map_comp _ _ _
      rw [hdisc]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmc.symm))).trans
          (Category.assoc _ _ _).symm)
    exact hNewInv.trans (hmid.trans hOldInv.symm)
  exact isRepresentableWith_of_iso (f := φOld) (g := φNew)
    (TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} p i e₁ e₂ hw) hφOld_et

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_atlas_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The geometric lift to the normalization sources: the morphism `Z → W` from the chart
data of `flat_pullback_normalized_divisor_local_orders_valuation`, composed with the
normalization map of `Z`, is a dominant morphism from the normal source of `N` to `W`, so
by the universal property of normalization it lifts to a morphism `g` from the source of
`N` to the source of `ν` over `Spec K`. This is the geometric half of
`flat_pullback_normalized_divisor_local_orders_lift`; the function-field pullback along
`g` is `flat_pullback_normalized_divisor_local_orders_lift_psi`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (φ : substackFunctionField Y W →+* substackFunctionField X Z)
    (hPull :
      let AW := selectedCoarseDenseAffineOpen Y W
      let AZ := selectedCoarseDenseAffineOpen X Z
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
      letI : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
      ∃ (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
        (c : AZ.1 ⟶ AW.1)
        (U : Scheme.{u}) (i : U ⟶ AZ.2.2.1) (j : U ⟶ AW.2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp AW.2.1.left)) ∧
        yoneda.map i ≫ AZ.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ AW.2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) :
    ∃ (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source)),
      Nonempty
        ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
            (ClosedSubstack.inclusionOver Y W.W).left :
            N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
          N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) := by
  classical
  obtain ⟨fZ, c, C, i, j, hfZmod, hmod2, hchart, hi_open, hi_dense, hC_int, hi_dom, hj_dom,
    _hφ⟩ := hPull
  obtain ⟨U, p, _haff, hlft, hEt, hSurj, hgen⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic K hX hY f hf n hn k hk
      W hW ν Z hZ N hd fZ hfZmod c C i j hmod2 hchart hi_open hi_dense hC_int hi_dom hj_dom
  have hUloc : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have hUnormal : IsNormalScheme U.left := N.normal U.left p.left hEt hSurj
  have hqstr : ∀ (S : Scheme.{u}) (h : S ⟶ U.left),
      (W.W.toStackOver Y).str (((p.left ≫ N.nu.left ≫ fZ.left).app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U.left)) from ⟨⟨h⟩⟩)) = h ≫ U.hom := by
    intro S h
    change (W.W.toStackOver Y).str
      ((fZ.left.app (.mk (op S))).toFunctor.obj
        ((N.nu.left.app (.mk (op S))).toFunctor.obj
          ((p.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩))) = h ≫ U.hom
    calc (W.W.toStackOver Y).str
          ((fZ.left.app (.mk (op S))).toFunctor.obj
            ((N.nu.left.app (.mk (op S))).toFunctor.obj
              ((p.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩)))
        = (Z.W.toStackOver X).str
            ((N.nu.left.app (.mk (op S))).toFunctor.obj
              ((p.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩)) :=
          StackOver.Hom.str_app fZ S _
      _ = N.source.str ((p.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩) :=
          StackOver.Hom.str_app N.nu S _
      _ = (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver _).str ⟨⟨h⟩⟩ :=
          StackOver.Hom.str_app p S _
      _ = h ≫ U.hom := rfl
  obtain ⟨pLeft, hpLeft_base, ⟨eTL⟩⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_g_scheme_normal ν U.left U.hom
      (p.left ≫ N.nu.left ≫ fZ.left) hqstr hgen
  let ψLeft : (schemeStack U.left).toSchPseudofunctor ⟶
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor :=
    ν.sourceWhole.W.lift pLeft (fun _ _ => by rw [ν.source_is_whole]; trivial)
  have hliftcomp : ψLeft.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left =
      pLeft :=
    ν.sourceWhole.W.lift_comp_inclusion pLeft _
  have hψstr' : ∀ (T : Scheme.{u})
      (x : (schemeStack U.left).toSchPseudofunctor.obj (.mk (op T))),
      (ν.sourceWhole.W.toStackOver ν.source).str ((ψLeft.app (.mk (op T))).toFunctor.obj x) =
        (schemeOverStack (Over.mk U.hom)).str x := by
    intro T x
    obtain ⟨⟨h⟩⟩ := x
    have hpt : ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
          (.mk (op T))).toFunctor.obj ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) =
        ((pLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) :=
      congrArg (fun F => ((F.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) hliftcomp
    calc (ν.sourceWhole.W.toStackOver ν.source).str
          ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)
        = ν.source.str (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
            (.mk (op T))).toFunctor.obj ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) :=
          (StackOver.Hom.str_app (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W) T _).symm
      _ = ν.source.str ((pLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) :=
          congrArg ν.source.str hpt
      _ = (schemeOverStack (Over.mk U.hom)).str ⟨⟨h⟩⟩ :=
          congrArg (pt (yoneda.obj (Spec (CommRingCat.of K))))
            (congrArg (fun F => ((F.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) hpLeft_base)
  let ψSO : StackOver.Hom (schemeOverStack (Over.mk U.hom))
      (ν.sourceWhole.W.toStackOver ν.source) :=
    StackOver.Hom.mk' ψLeft hψstr'
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨hEt.1, hEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
    haveI := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas N.source.X.toSchPseudofunctor := ⟨U.left, p.left, hsmooth, hSurj⟩
  have hatlas : N.source.atlasStr A = U.hom := by
    show N.source.str ((p.left.app (.mk (op U.left))).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩) = U.hom
    rw [StackOver.Hom.str_app p U.left ⟨⟨𝟙 U.left⟩⟩]
    exact Category.id_comp U.hom
  have hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      (ν.sourceWhole.W.toStackOver ν.source).str
        ((ψSO.left.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) =
        h ≫ N.source.atlasStr A := by
    intro T h
    rw [hatlas]
    exact hψstr' T ⟨⟨h⟩⟩
  obtain ⟨mZ⟩ := hfZmod
  haveI : ∀ a, IsIso (mZ.app a) := by
    intro a
    haveI : ∀ x, IsIso ((mZ.app a).toNatTrans.app x) := fun x => inferInstance
    exact Cat.Hom₂.isIso_of_isIso_app (mZ.app a)
  haveI : IsIso (Pseudofunctor.StrongTrans.Hom.of mZ) :=
    Pseudofunctor.StrongTrans.isIso_of_isIso_app _
  let eZ : (fZ.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        (Z.W.toStackOver X).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) :=
    asIso (Pseudofunctor.StrongTrans.Hom.of mZ)
  have hliftcomp' : ψLeft ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left =
      pLeft := hliftcomp
  have hψiso : ((ψSO.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left : (schemeStack U.left).toSchPseudofunctor ⟶
          (W.W.toStackOver Y).X.toSchPseudofunctor) ≅
      (p.left ≫ N.nu.left ≫ fZ.left) := by
    show (((ψLeft ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left : (schemeStack U.left).toSchPseudofunctor ⟶
          (W.W.toStackOver Y).X.toSchPseudofunctor) ≅ _)
    exact Bicategory.whiskerRightIso (eqToIso hliftcomp') ν.nu.left ≪≫ eTL
  let pf : (schemeStack U.left).toSchPseudofunctor ⟶ N.source.X.toSchPseudofunctor :=
    p.left
  have κstep1 : (((ψSO.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((p.left ≫ N.nu.left ≫ fZ.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left) :=
    Bicategory.whiskerRightIso hψiso (ClosedSubstack.inclusionOver Y W.W).left
  have κstep2 : ((pf ≫ (N.nu.left ≫ fZ.left)) ≫
        (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (((pf ≫ N.nu.left) ≫ fZ.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left) :=
    Bicategory.whiskerRightIso (α_ pf N.nu.left fZ.left).symm
      (ClosedSubstack.inclusionOver Y W.W).left
  have κstep3 : (((pf ≫ N.nu.left) ≫ fZ.left) ≫
        (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((pf ≫ N.nu.left) ≫ (fZ.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)) :=
    α_ (pf ≫ N.nu.left) fZ.left (ClosedSubstack.inclusionOver Y W.W).left
  have κstep4 : ((pf ≫ N.nu.left) ≫ (fZ.left ≫
        (ClosedSubstack.inclusionOver Y W.W).left) :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((pf ≫ N.nu.left) ≫ ((ClosedSubstack.inclusionOver X Z.W).left ≫ f.left)) :=
    Bicategory.whiskerLeftIso (pf ≫ N.nu.left) eZ
  have κstep5 : ((pf ≫ N.nu.left) ≫ ((ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (pf ≫ N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) :=
    (α_ pf N.nu.left ((ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
  let κ : (((ψSO.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (p.left ≫ N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) :=
    κstep1 ≪≫ κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5
  obtain ⟨θ, hθnat, hθcoc, hθκ⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_g_theta K W ν Z N f fZ ⟨mZ⟩ A
     hUnormal hUloc ψSO.left ⟨hψiso⟩ hgen κ
  have hAlg : IsAlgebraicStack (ν.sourceWhole.W.toStackOver ν.source).X :=
    (closedSubstack_is_delignemumford ν.source ν.sourceWhole).isAlgebraicStack
  obtain ⟨gSO, μ, hμiso, hμθ⟩ :=
    StacksBridge.exists_hom_of_atlasDescent_toStack A hAlg ψSO.left hψstr θ hθnat hθcoc
  let lg : N.source.X.toSchPseudofunctor ⟶
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor := gSO.left
  let liν : (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor ⟶
      ν.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  let lnν : ν.source.X.toSchPseudofunctor ⟶
      (W.W.toStackOver Y).X.toSchPseudofunctor := ν.nu.left
  let liY : (W.W.toStackOver Y).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver Y W.W).left
  let pSO : StackOver.Hom N.source Y := StackOver.Hom.mk' (((lg ≫ liν) ≫ lnν) ≫ liY) (by
    intro T x
    change Y.str (((liY.app (.mk (op T))).toFunctor.obj
      ((lnν.app (.mk (op T))).toFunctor.obj
        ((liν.app (.mk (op T))).toFunctor.obj
          ((lg.app (.mk (op T))).toFunctor.obj x))))) = N.source.str x
    calc Y.str (((liY.app (.mk (op T))).toFunctor.obj
            ((lnν.app (.mk (op T))).toFunctor.obj
              ((liν.app (.mk (op T))).toFunctor.obj
                ((lg.app (.mk (op T))).toFunctor.obj x)))))
        = (W.W.toStackOver Y).str ((lnν.app (.mk (op T))).toFunctor.obj
            ((liν.app (.mk (op T))).toFunctor.obj
              ((lg.app (.mk (op T))).toFunctor.obj x))) :=
          StackOver.Hom.str_app (ClosedSubstack.inclusionOver Y W.W) T _
      _ = ν.source.str ((liν.app (.mk (op T))).toFunctor.obj
            ((lg.app (.mk (op T))).toFunctor.obj x)) :=
          StackOver.Hom.str_app ν.nu T _
      _ = (ν.sourceWhole.W.toStackOver ν.source).str
            ((lg.app (.mk (op T))).toFunctor.obj x) :=
          StackOver.Hom.str_app (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W) T _
      _ = N.source.str x := StackOver.Hom.str_app gSO T _)
  let qSO : N.source.toOver ⟶ Y.toOver :=
    N.nu ≫ ClosedSubstack.inclusionOver X Z.W ≫ f
  let ψ' : (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    ((ψSO.left ≫ liν) ≫ lnν) ≫ liY
  let θY : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ'.app (.mk (op T))).toFunctor.obj a ≅
        (ψ'.app (.mk (op T))).toFunctor.obj b) :=
    by
      intro T a b e
      exact (((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.mapIso (θ e)
  let aM : (schemeStack A.U).toSchPseudofunctor ⟶ N.source.X.toSchPseudofunctor := A.map
  let assocIso : (aM ≫ (((lg ≫ liν) ≫ lnν) ≫ liY)) ≅ (((aM.vcomp lg) ≫ liν) ≫ lnν) ≫ liY :=
    (α_ aM ((lg ≫ liν) ≫ lnν) liY).symm ≪≫
    Bicategory.whiskerRightIso (α_ aM (lg ≫ liν) lnν).symm liY ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso (α_ aM lg liν).symm lnν) liY
  let ηp : Pseudofunctor.StrongTrans.Modification (A.map.vcomp pSO.left) ψ' :=
    (assocIso.hom ≫ Pseudofunctor.StrongTrans.whiskerRight
      (Pseudofunctor.StrongTrans.whiskerRight
        (Pseudofunctor.StrongTrans.whiskerRight
          (Pseudofunctor.StrongTrans.Hom.of μ) liν) lnν) liY).as
  let ηq : Pseudofunctor.StrongTrans.Modification (A.map.vcomp qSO.left) ψ' :=
    κ.inv.as
  have hηpiso : ∀ (T : Scheme.{u})
      (x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηp.app (.mk (op T))).toNatTrans.app x) := by
    intro T x
    haveI := hμiso T x
    haveI : IsIso ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app x) :=
      ⟨(assocIso.inv.as.app (.mk (op T))).toNatTrans.app x,
        congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) assocIso.hom_inv_id,
        congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) assocIso.inv_hom_id⟩
    change IsIso ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app x ≫
      (((liY.app (.mk (op T))).toFunctor.map
        ((lnν.app (.mk (op T))).toFunctor.map
          ((liν.app (.mk (op T))).toFunctor.map
            ((μ.app (.mk (op T))).toNatTrans.app x))))))
    infer_instance
  have hκinv : ∀ (T : Scheme.{u})
      (x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((κ.inv.as.app (.mk (op T))).toNatTrans.app x) := by
    intro T x
    refine ⟨(κ.hom.as.app (.mk (op T))).toNatTrans.app x, ?_, ?_⟩
    · exact congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) κ.inv_hom_id
    · exact congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) κ.hom_inv_id
  have hηqiso : ∀ (T : Scheme.{u})
      (x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηq.app (.mk (op T))).toNatTrans.app x) :=
    fun T x => hκinv T x
  have hηpθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((pSO.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
          (ηp.app (.mk (op T))).toNatTrans.app b =
        (ηp.app (.mk (op T))).toNatTrans.app a ≫ (θY e).hom := by
    intro T a b e
    have hμ' := congrArg ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map) (hμθ e)
    have hμ2 : ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
          ((lg.app (.mk (op T))).toFunctor.mapIso e).hom) ≫
        ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
          ((μ.app (.mk (op T))).toNatTrans.app b)) =
      ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
          ((μ.app (.mk (op T))).toNatTrans.app a)) ≫
        ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map (θ e).hom) :=
      (Functor.map_comp _ _ _).symm.trans (hμ'.trans (Functor.map_comp _ _ _))
    have hcomp : ∀ x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)),
        (assocIso.hom.as.app (.mk (op T))).toNatTrans.app x = 𝟙 _ := by
      intro x
      simp [assocIso]
      exact (CategoryTheory.Cat.Hom₂.comp_app (𝟙 _) (𝟙 _) x).trans (by simp)
    have hassoc : (((((lg ≫ liν) ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (assocIso.hom.as.app (.mk (op T))).toNatTrans.app b =
      (assocIso.hom.as.app (.mk (op T))).toNatTrans.app a ≫
        ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
          ((lg.app (.mk (op T))).toFunctor.mapIso e).hom) := by
      rw [hcomp b, hcomp a]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    change (((((lg ≫ liν) ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.mapIso e).hom ≫
        ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app b ≫
          ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
            ((μ.app (.mk (op T))).toNatTrans.app b))) =
      ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app a ≫
          ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map
            ((μ.app (.mk (op T))).toNatTrans.app a))) ≫ (θY e).hom
    exact ((Category.assoc ((((((lg ≫ liν) ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.mapIso e).hom) ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app b) (((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map ((μ.app (.mk (op T))).toNatTrans.app b)))).symm.trans
      (congrArg (fun m => m ≫ ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map ((μ.app (.mk (op T))).toNatTrans.app b))) hassoc)).trans
      ((Category.assoc ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app a) (((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map ((lg.app (.mk (op T))).toFunctor.mapIso e).hom)) (((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map ((μ.app (.mk (op T))).toNatTrans.app b)))).trans
        ((congrArg (fun m => (assocIso.hom.as.app (.mk (op T))).toNatTrans.app a ≫ m) hμ2).trans (Category.assoc ((assocIso.hom.as.app (.mk (op T))).toNatTrans.app a) (((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map ((μ.app (.mk (op T))).toNatTrans.app a))) (((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.map (θ e).hom))).symm))
  have hηqθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((qSO.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
          (ηq.app (.mk (op T))).toNatTrans.app b =
        (ηq.app (.mk (op T))).toNatTrans.app a ≫ (θY e).hom := by
    intro T a b e
    have h := hθκ e
    have ha1 : (κ.hom.as.app (.mk (op T))).toNatTrans.app a ≫
        (κ.inv.as.app (.mk (op T))).toNatTrans.app a = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app a) κ.hom_inv_id
    have hb1 : (κ.hom.as.app (.mk (op T))).toNatTrans.app b ≫
        (κ.inv.as.app (.mk (op T))).toNatTrans.app b = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app b) κ.hom_inv_id
    have ha1inv : (κ.inv.as.app (.mk (op T))).toNatTrans.app a ≫
        (κ.hom.as.app (.mk (op T))).toNatTrans.app a = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app a) κ.inv_hom_id
    have key : ∀ {C : Type (u + 1)} [Category.{u} C] {P Q R S : C}
        {ka : P ⟶ R} {ia : R ⟶ P} {kb : Q ⟶ S} {ib : S ⟶ Q} {e : R ⟶ S} {t : P ⟶ Q},
        ka ≫ ia = 𝟙 P → ia ≫ ka = 𝟙 R → kb ≫ ib = 𝟙 Q → t ≫ kb = ka ≫ e →
        e ≫ ib = ia ≫ t := by
      intro C _ P Q R S ka ia kb ib e t hka hik hkb hkbt
      haveI : IsIso ka := ⟨ia, hka, hik⟩
      apply (cancel_epi ka).mp
      conv_lhs => rw [← Category.assoc, ← hkbt, Category.assoc, hkb, Category.comp_id]
      conv_rhs => rw [← Category.assoc, hka, Category.id_comp]
    change (((N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left).app
        (.mk (op T))).toFunctor.mapIso e).hom ≫
        (κ.inv.as.app (.mk (op T))).toNatTrans.app b =
      (κ.inv.as.app (.mk (op T))).toNatTrans.app a ≫
        ((((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
          (ClosedSubstack.inclusionOver Y W.W).left).app (.mk (op T))).toFunctor.mapIso
            (θ e)).hom
    exact key ha1 ha1inv hb1 h
  obtain ⟨ηpq, hηpqiso, -⟩ :=
    StacksBridge.modification_unique_of_atlasAgreement A hY.1.isAlgebraicStack
      pSO qSO ψ' ηp ηq hηpiso hηqiso θY hηpθ hηqθ
  haveI : ∀ a, IsIso (ηpq.app a) := by
    intro a
    obtain ⟨⟨T⟩⟩ := a
    haveI : ∀ x, IsIso ((ηpq.app ⟨op T⟩).toNatTrans.app x) := fun x => hηpqiso T x
    exact Cat.Hom₂.isIso_of_isIso_app _
  haveI : IsIso (Pseudofunctor.StrongTrans.Hom.of ηpq) :=
    Pseudofunctor.StrongTrans.isIso_of_isIso_app _
  let eηpq : (((lg ≫ liν) ≫ lnν) ≫ liY) ≅
      (N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left) :=
    asIso (Pseudofunctor.StrongTrans.Hom.of ηpq)
  refine ⟨gSO, ⟨?_⟩⟩
  exact (α_ lg liν (lnν ≫ liY)).symm ≪≫ (α_ (lg ≫ liν) lnν liY).symm ≪≫ eηpq
end HodgeAtoms.Stack

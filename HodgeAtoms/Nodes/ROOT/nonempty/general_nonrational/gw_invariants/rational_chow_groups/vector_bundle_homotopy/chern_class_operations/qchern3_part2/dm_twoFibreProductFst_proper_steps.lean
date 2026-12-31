module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- After any scheme base change, the factor swap gives a homeomorphism of point spaces over the test scheme. -/
@[blueprint "dmStacks_twoFibreProductFst_swap_points"]
theorem dmStacks_twoFibreProductFst_swap_points {B : Scheme.{u}} {X Y Z : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) X.X) :
    ∃ e : @Homeomorph (dmFiniteTypeProperStacks.points
        (twoFibreProductStack (StackOver.twoFibreProductFst p g).left t'))
      (dmFiniteTypeProperStacks.points
        (twoFibreProductStack (StackOver.twoFibreProductSnd g p).left t'))
      (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _),
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack (StackOver.twoFibreProductFst p g).left t')
        (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left t'))) =
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack (StackOver.twoFibreProductSnd g p).left t')
        (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd g p).left t'))) ∘
        e.toFun := by
  let pL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gL : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let qL := (StackOver.twoFibreProductFst p g).left
  let qL2 := (StackOver.twoFibreProductSnd g p).left
  let σ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pL gL
  let σ' := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} gL pL
  let γ₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qL t'
  let γ₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL t'
  let δ₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qL2 t'
  let δ₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL2 t'
  let θSmap : (γ₁ ≫ σ) ≫ qL2 ≅ γ₂ ≫ t' :=
    α_ γ₁ σ qL2 ≪≫ Bicategory.whiskerLeftIso γ₁
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} pL gL) ≪≫
      twoFibreProductComm.{u, u + 1} qL t'
  let Smap : (twoFibreProductStack qL t').toSchPseudofunctor ⟶
      (twoFibreProductStack qL2 t').toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} qL2 t' (γ₁ ≫ σ) γ₂ θSmap
  let θSmapI : (δ₁ ≫ σ') ≫ qL ≅ δ₂ ≫ t' :=
    α_ δ₁ σ' qL ≪≫ Bicategory.whiskerLeftIso δ₁
      (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} gL pL) ≪≫
      twoFibreProductComm.{u, u + 1} qL2 t'
  let SmapI : (twoFibreProductStack qL2 t').toSchPseudofunctor ⟶
      (twoFibreProductStack qL t').toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} qL t' (δ₁ ≫ σ') δ₂ θSmapI
  let A1 : StackInGroupoids.{u} := twoFibreProductStack qL t'
  let A2 : StackInGroupoids.{u} := twoFibreProductStack qL2 t'
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points A1) :=
    dmFiniteTypeProperStacks.pointsTopology A1
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points A2) :=
    dmFiniteTypeProperStacks.pointsTopology A2
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  let eFun : dmFiniteTypeProperStacks.points A1 → dmFiniteTypeProperStacks.points A2 :=
    Classical.choose (points_map_continuous (X := A1) (Y := A2) Smap)
  let eInv : dmFiniteTypeProperStacks.points A2 → dmFiniteTypeProperStacks.points A1 :=
    Classical.choose (points_map_continuous (X := A2) (Y := A1) SmapI)
  have heFun_cont : Continuous eFun :=
    (Classical.choose_spec (points_map_continuous (X := A1) (Y := A2) Smap)).1
  have heInv_cont : Continuous eInv :=
    (Classical.choose_spec (points_map_continuous (X := A2) (Y := A1) SmapI)).1
  have heFun_field : ∀ a : StackFieldPoint A1.toSchPseudofunctor,
      eFun (show dmFiniteTypeProperStacks.points A1 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints A1)) =
        (show dmFiniteTypeProperStacks.points A2 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (Smap.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints A2)) := by
    intro a
    dsimp [eFun]
    rw [pointsMaps_choose_eq (X := A1) (Y := A2) Smap]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := A1) (Y := A2) Smap)).2 a
  have heInv_field : ∀ a : StackFieldPoint A2.toSchPseudofunctor,
      eInv (show dmFiniteTypeProperStacks.points A2 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints A2)) =
        (show dmFiniteTypeProperStacks.points A1 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (SmapI.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints A1)) := by
    intro a
    dsimp [eInv]
    rw [pointsMaps_choose_eq (X := A2) (Y := A1) SmapI]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := A2) (Y := A1) SmapI)).2 a
  have hθS : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A1.toSchPseudofunctor.obj b),
      (θSmap.hom.as.app b).toNatTrans.app x = x.iso.hom := by
    intro b x
    show ((α_ γ₁ σ qL2 ≪≫ Bicategory.whiskerLeftIso γ₁
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} pL gL) ≪≫
      twoFibreProductComm.{u, u + 1} qL t').hom.as.app b).toNatTrans.app x = x.iso.hom
    change 𝟙 _ ≫ 𝟙 _ ≫ ((twoFibreProductComm.{u, u + 1} qL t').hom.as.app b).toNatTrans.app x =
      x.iso.hom
    rw [Category.id_comp, Category.id_comp]
    exact TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} qL t' b x
  have hθI : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : A2.toSchPseudofunctor.obj b),
      (θSmapI.hom.as.app b).toNatTrans.app y = y.iso.hom := by
    intro b y
    show ((α_ δ₁ σ' qL ≪≫ Bicategory.whiskerLeftIso δ₁
      (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} gL pL) ≪≫
      twoFibreProductComm.{u, u + 1} qL2 t').hom.as.app b).toNatTrans.app y = y.iso.hom
    change 𝟙 _ ≫ 𝟙 _ ≫ ((twoFibreProductComm.{u, u + 1} qL2 t').hom.as.app b).toNatTrans.app y =
      y.iso.hom
    rw [Category.id_comp, Category.id_comp]
    exact TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} qL2 t' b y
  have hobj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A1.toSchPseudofunctor.obj b),
      ((SmapI.app b).toFunctor.obj ((Smap.app b).toFunctor.obj x)) ≅ x :=
    fun b x => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      change (qL.app b).toFunctor.map (𝟙 _) ≫ x.iso.hom =
        (θSmapI.hom.as.app b).toNatTrans.app ((Smap.app b).toFunctor.obj x) ≫
          (t'.app b).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
      rw [hθI]
      change x.iso.hom = (θSmap.hom.as.app b).toNatTrans.app x
      rw [hθS])
  have hobj' : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : A2.toSchPseudofunctor.obj b),
      ((Smap.app b).toFunctor.obj ((SmapI.app b).toFunctor.obj y)) ≅ y :=
    fun b y => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      change (qL2.app b).toFunctor.map (𝟙 _) ≫ y.iso.hom =
        (θSmap.hom.as.app b).toNatTrans.app ((SmapI.app b).toFunctor.obj y) ≫
          (t'.app b).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
      rw [hθS]
      change y.iso.hom = (θSmapI.hom.as.app b).toNatTrans.app y
      rw [hθI])
  have hleft : Function.LeftInverse eInv eFun := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      have h1 := heFun_field ⟨a.S, a.isSpecOfField, a.x⟩
      have h2 := heInv_field ⟨a.S, a.isSpecOfField, (Smap.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      rw [h1, h2]
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      refine (A1.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso ?_
      exact hobj ⟨op a.S⟩ a.x
  have hright : Function.RightInverse eInv eFun := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      have h1 := heInv_field ⟨a.S, a.isSpecOfField, a.x⟩
      have h2 := heFun_field ⟨a.S, a.isSpecOfField, (SmapI.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      rw [h1, h2]
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      refine (A2.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso ?_
      exact hobj' ⟨op a.S⟩ a.x
  let e : dmFiniteTypeProperStacks.points A1 ≃ₜ dmFiniteTypeProperStacks.points A2 :=
    { toFun := eFun
      invFun := eInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := heFun_cont
      continuous_invFun := heInv_cont }
  refine ⟨e, ?_⟩
  let f1 : dmFiniteTypeProperStacks.points A1 →
      dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := A1) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL t'))
  let f2 : dmFiniteTypeProperStacks.points A2 →
      dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := A2) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL2 t'))
  have hf1_field : ∀ a : StackFieldPoint A1.toSchPseudofunctor,
      f1 (show dmFiniteTypeProperStacks.points A1 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints A1)) =
        (show dmFiniteTypeProperStacks.points (schemeStack T) from
          (Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL t').app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints (schemeStack T))) := by
    intro a
    dsimp [f1]
    rw [pointsMaps_choose_eq (X := A1) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL t')]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := A1)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL t'))).2 a
  have hf2_field : ∀ a : StackFieldPoint A2.toSchPseudofunctor,
      f2 (show dmFiniteTypeProperStacks.points A2 from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints A2)) =
        (show dmFiniteTypeProperStacks.points (schemeStack T) from
          (Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL2 t').app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints (schemeStack T))) := by
    intro a
    dsimp [f2]
    rw [pointsMaps_choose_eq (X := A2) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL2 t')]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := A2)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL2 t'))).2 a
  funext z
  induction z using Quot.ind with
  | _ a =>
    change f1 _ = f2 (eFun _)
    rw [hf1_field ⟨a.S, a.isSpecOfField, a.x⟩,
      heFun_field ⟨a.S, a.isSpecOfField, a.x⟩,
      hf2_field ⟨a.S, a.isSpecOfField, (Smap.app ⟨op a.S⟩).toFunctor.obj a.x⟩]
    refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact ((schemeStack T).toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso (Iso.refl _)

/-- The inverse image of a compact open under the base-changed first projection is compact. -/
@[blueprint "dmStacks_twoFibreProductFst_isProper_compact"]
theorem dmStacks_twoFibreProductFst_isProper_compact {B : Scheme.{u}} {X Y Z : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hg : IsProperMorphismDMStacks hZ hY g) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) X.X)
      (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
        ((Classical.choose (points_map_continuous
          (X := twoFibreProductStack (StackOver.twoFibreProductFst p g).left t')
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left t'))) ⁻¹'
          V) := by
  intro T t' V hVopen hVcompact
  obtain ⟨e, he⟩ := dmStacks_twoFibreProductFst_swap_points p g T t'
  have hpre := pullback_proper_compact g p hZ hY hX hg T t' V hVopen hVcompact
  rw [he, Set.preimage_comp]
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (StackOver.twoFibreProductFst p g).left t')) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (StackOver.twoFibreProductSnd g p).left t')) :=
    dmFiniteTypeProperStacks.pointsTopology _
  exact e.isCompact_preimage.mpr hpre

/-- The base-changed first projection is locally of finite type on smooth atlases. -/
@[blueprint "dmStacks_twoFibreProductFst_isProper_lft"]
theorem dmStacks_twoFibreProductFst_isProper_lft {B : Scheme.{u}} {X Y Z : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hg : IsProperMorphismDMStacks hZ hY g) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) X.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductFst p g).left t')),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left t')))) := by
  have hWft := twoFibreProduct_finiteType p g hX.1 hY.1 hZ.1
    hX.2.1 hY.2.1 hZ.2.1 hX.2.2 hY.2.2 hZ.2.2
  rcases hWft with ⟨hWalg, ⟨A₀, _, hA₀lft⟩⟩
  have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.twoFibreProduct p g) := ⟨hWalg, A₀, hA₀lft⟩
  intro T t' A
  let p' : StackOver.Hom (StackOver.twoFibreProduct p g) X :=
    StackOver.twoFibreProductFst p g
  let Z : StackOver T := ⟨twoFibreProductStack p'.left t',
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'⟩
  have hZ : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Z := by
    simpa [Z] using stackBaseChange_locallyOfFiniteType p' hWlft hX.2.2.1 t'
  have hAll : ∀ A' : SmoothAtlas Z.X.toSchPseudofunctor,
      LocallyOfFiniteType (Z.atlasStr A') :=
    (finite_type_atlas_criterion Z hZ.1).1.mpr hZ
  have hEq : yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'))) = Z.atlasStr A := by
    let φ := homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'))
    have hmap : (yoneda.map (yoneda.preimage φ)).app (op A.U) (𝟙 A.U) = φ.app (op A.U) (𝟙 A.U) :=
      congrFun (congrArg (fun η => (η.app (op A.U) : _ → _)) (yoneda.map_preimage φ)) (𝟙 A.U)
    have hlhs : ∀ f : A.U ⟶ T, (yoneda.map f).app (op A.U) (𝟙 A.U) = f := fun f => by
      simp
    rw [← hlhs (yoneda.preimage φ), hmap]
    rfl
  rw [hEq]
  exact hAll A

/-- Swapping the factors on both sides induces a proper map between the relative self-products of stacks in groupoids. -/
@[blueprint "dmStacks_twoFiberProduct_swapSelf_isProperStack_groupoid"]
private theorem dmStacks_twoFiberProduct_swapSelf_isProperStack_groupoid
    {F G H : StackInGroupoids.{u}}
    (α : F.toSchPseudofunctor ⟶ G.toSchPseudofunctor)
    (β : H.toSchPseudofunctor ⟶ G.toSchPseudofunctor) :
    IsProperStack (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α) ≫
        TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α) ≫
        TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α)
      (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α))
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α))
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α) ≪≫
        twoFibreProductComm.{u, u + 1}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α))
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α).symm ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α))
          (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)).symm)) := by
  let p1 : TauCeti.Stack.twoFiberProduct.{u + 1, u} α β ⟶ F.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β
  let p2 : TauCeti.Stack.twoFiberProduct.{u + 1, u} α β ⟶ H.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β
  let q1 : TauCeti.Stack.twoFiberProduct.{u + 1, u} β α ⟶ H.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} β α
  let q2 : TauCeti.Stack.twoFiberProduct.{u + 1, u} β α ⟶ F.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α
  let σ : TauCeti.Stack.twoFiberProduct.{u + 1, u} β α ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} α β :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α
  let τ : TauCeti.Stack.twoFiberProduct.{u + 1, u} α β ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} β α :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β
  let fstS := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q2 q2
  let sndS := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q2 q2
  let fstT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p1 p1
  let sndT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p1 p1
  let θΦ : (fstS ≫ σ) ≫ p1 ≅ (sndS ≫ σ) ≫ p1 :=
    α_ fstS σ p1 ≪≫ Bicategory.whiskerLeftIso fstS
      (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α) ≪≫
      twoFibreProductComm.{u, u + 1} q2 q2 ≪≫
      Bicategory.whiskerLeftIso sndS
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α).symm ≪≫
      (α_ sndS σ p1).symm
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} q2 q2 ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p1 p1 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p1 p1 (fstS ≫ σ) (sndS ≫ σ) θΦ
  let θΨ : (fstT ≫ τ) ≫ q2 ≅ (sndT ≫ τ) ≫ q2 :=
    α_ fstT τ q2 ≪≫ Bicategory.whiskerLeftIso fstT
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β) ≪≫
      twoFibreProductComm.{u, u + 1} p1 p1 ≪≫
      Bicategory.whiskerLeftIso sndT
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β).symm ≪≫
      (α_ sndT τ q2).symm
  let Ψ : TauCeti.Stack.twoFiberProduct.{u + 1, u} p1 p1 ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q2 q2 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q2 q2 (fstT ≫ τ) (sndT ≫ τ) θΨ
  let hσσ : σ ≫ τ ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} β α) :=
    TauCeti.Stack.twoFiberProduct.isoMk β α
      (α_ σ τ q1 ≪≫ Bicategory.whiskerLeftIso σ
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} α β) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} β α ≪≫ (λ_ q1).symm)
      (α_ σ τ q2 ≪≫ Bicategory.whiskerLeftIso σ
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α ≪≫ (λ_ q2).symm)
      (by
        ext b x
        change (β.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ (α.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
        simp)
  let hττ : τ ≫ σ ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) :=
    TauCeti.Stack.twoFiberProduct.isoMk α β
      (α_ τ σ p1 ≪≫ Bicategory.whiskerLeftIso τ
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β ≪≫ (λ_ p1).symm)
      (α_ τ σ p2 ≪≫ Bicategory.whiskerLeftIso τ
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} β α) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} α β ≪≫ (λ_ p2).symm)
      (by
        ext b x
        change (α.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ (β.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
        simp)
  let eΦΨfst : (Φ ≫ Ψ) ≫ fstS ≅
      𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} q2 q2) ≫ fstS :=
    α_ Φ Ψ fstS ≪≫ Bicategory.whiskerLeftIso Φ
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} q2 q2
        (fstT ≫ τ) (sndT ≫ τ) θΨ) ≪≫
      (α_ Φ fstT τ).symm ≪≫ Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p1 p1
        (fstS ≫ σ) (sndS ≫ σ) θΦ) τ ≪≫
      α_ fstS σ τ ≪≫ Bicategory.whiskerLeftIso fstS hσσ ≪≫
      ρ_ fstS ≪≫ (λ_ fstS).symm
  let eΦΨsnd : (Φ ≫ Ψ) ≫ sndS ≅
      𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} q2 q2) ≫ sndS :=
    α_ Φ Ψ sndS ≪≫ Bicategory.whiskerLeftIso Φ
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} q2 q2
        (fstT ≫ τ) (sndT ≫ τ) θΨ) ≪≫
      (α_ Φ sndT τ).symm ≪≫ Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p1 p1
        (fstS ≫ σ) (sndS ≫ σ) θΦ) τ ≪≫
      α_ sndS σ τ ≪≫ Bicategory.whiskerLeftIso sndS hσσ ≪≫
      ρ_ sndS ≪≫ (λ_ sndS).symm
  let hΦΨ : Φ ≫ Ψ ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} q2 q2) :=
    TauCeti.Stack.twoFiberProduct.isoMk q2 q2 eΦΨfst eΦΨsnd (by
      ext b x
      simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app, Category.id_comp, Category.comp_id,
        twoFibreProductComm,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      have h_e1 : (eΦΨfst.hom.as.app b).toNatTrans.app x =
          (hσσ.hom.as.app b).toNatTrans.app ((fstS.app b).toFunctor.obj x) := by
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, eΦΨfst,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.liftCompFst,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        erw [Cat.whiskerLeft_app]
        erw [Cat.whiskerLeft_app]
        change (𝟙 _ ≫ 𝟙 _ ≫ (hσσ.hom.as.app b).toNatTrans.app
            ((fstS.app b).toFunctor.obj x) ≫ (𝟙 _ ≫ 𝟙 _)) =
          (hσσ.hom.as.app b).toNatTrans.app ((fstS.app b).toFunctor.obj x)
        simp
      have h_e2 : (eΦΨsnd.hom.as.app b).toNatTrans.app x =
          (hσσ.hom.as.app b).toNatTrans.app ((sndS.app b).toFunctor.obj x) := by
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, eΦΨsnd,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.liftCompSnd,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        erw [Cat.whiskerLeft_app]
        erw [Cat.whiskerLeft_app]
        change (𝟙 _ ≫ 𝟙 _ ≫ (hσσ.hom.as.app b).toNatTrans.app
            ((sndS.app b).toFunctor.obj x) ≫ (𝟙 _ ≫ 𝟙 _)) =
          (hσσ.hom.as.app b).toNatTrans.app ((sndS.app b).toFunctor.obj x)
        simp
      have h_ΦΨiso : (((Φ ≫ Ψ).app b).toFunctor.obj x).iso.hom = x.iso.hom := by
        change (θΨ.hom.as.app b).toNatTrans.app ((Φ.app b).toFunctor.obj x) = x.iso.hom
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, θΨ,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          TauCeti.Stack.twoFiberProduct.swapCompSnd,
          TauCeti.Stack.twoFiberProduct.liftCompSnd,
          twoFibreProductComm, Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        change (𝟙 _ ≫ ((Φ.app b).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _) = x.iso.hom
        simp only [Category.id_comp, Category.comp_id]
        change (𝟙 _ ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ 𝟙 _) = x.iso.hom
        simp
      have h_qσσ : ∀ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} β α).obj b,
          (q2.app b).toFunctor.map ((hσσ.hom.as.app b).toNatTrans.app y) = 𝟙 _ := by
        intro y
        change (q2.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
        simp
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      change ((q2.app b).toFunctor.map ((eΦΨfst.hom.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _) =
        (𝟙 _ ≫ (((Φ ≫ Ψ).app b).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (q2.app b).toFunctor.map ((eΦΨsnd.hom.as.app b).toNatTrans.app x))
      rw [h_e1, h_e2, h_ΦΨiso]
      erw [h_qσσ ((fstS.app b).toFunctor.obj x), h_qσσ ((sndS.app b).toFunctor.obj x)]
      change (𝟙 _ ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _) = (𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ 𝟙 _)
      simp)
  let eΨΦfst : (Ψ ≫ Φ) ≫ fstT ≅
      𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} p1 p1) ≫ fstT :=
    α_ Ψ Φ fstT ≪≫ Bicategory.whiskerLeftIso Ψ
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p1 p1
        (fstS ≫ σ) (sndS ≫ σ) θΦ) ≪≫
      (α_ Ψ fstS σ).symm ≪≫ Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} q2 q2
        (fstT ≫ τ) (sndT ≫ τ) θΨ) σ ≪≫
      α_ fstT τ σ ≪≫ Bicategory.whiskerLeftIso fstT hττ ≪≫
      ρ_ fstT ≪≫ (λ_ fstT).symm
  let eΨΦsnd : (Ψ ≫ Φ) ≫ sndT ≅
      𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} p1 p1) ≫ sndT :=
    α_ Ψ Φ sndT ≪≫ Bicategory.whiskerLeftIso Ψ
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p1 p1
        (fstS ≫ σ) (sndS ≫ σ) θΦ) ≪≫
      (α_ Ψ sndS σ).symm ≪≫ Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} q2 q2
        (fstT ≫ τ) (sndT ≫ τ) θΨ) σ ≪≫
      α_ sndT τ σ ≪≫ Bicategory.whiskerLeftIso sndT hττ ≪≫
      ρ_ sndT ≪≫ (λ_ sndT).symm
  let hΨΦ : Ψ ≫ Φ ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} p1 p1) :=
    TauCeti.Stack.twoFiberProduct.isoMk p1 p1 eΨΦfst eΨΦsnd (by
      ext b x
      simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app, Category.id_comp, Category.comp_id,
        twoFibreProductComm,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      have h_e1 : (eΨΦfst.hom.as.app b).toNatTrans.app x =
          (hττ.hom.as.app b).toNatTrans.app ((fstT.app b).toFunctor.obj x) := by
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, eΨΦfst,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.liftCompFst,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        erw [Cat.whiskerLeft_app]
        erw [Cat.whiskerLeft_app]
        change (𝟙 _ ≫ 𝟙 _ ≫ (hττ.hom.as.app b).toNatTrans.app
            ((fstT.app b).toFunctor.obj x) ≫ (𝟙 _ ≫ 𝟙 _)) =
          (hττ.hom.as.app b).toNatTrans.app ((fstT.app b).toFunctor.obj x)
        simp
      have h_e2 : (eΨΦsnd.hom.as.app b).toNatTrans.app x =
          (hττ.hom.as.app b).toNatTrans.app ((sndT.app b).toFunctor.obj x) := by
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, eΨΦsnd,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.liftCompSnd,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        erw [Cat.whiskerLeft_app]
        erw [Cat.whiskerLeft_app]
        change (𝟙 _ ≫ 𝟙 _ ≫ (hττ.hom.as.app b).toNatTrans.app
            ((sndT.app b).toFunctor.obj x) ≫ (𝟙 _ ≫ 𝟙 _)) =
          (hττ.hom.as.app b).toNatTrans.app ((sndT.app b).toFunctor.obj x)
        simp
      have h_ΨΦiso : (((Ψ ≫ Φ).app b).toFunctor.obj x).iso.hom = x.iso.hom := by
        change (θΦ.hom.as.app b).toNatTrans.app ((Ψ.app b).toFunctor.obj x) = x.iso.hom
        simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, θΦ,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          TauCeti.Stack.twoFiberProduct.swapCompFst,
          TauCeti.Stack.twoFiberProduct.liftCompFst,
          twoFibreProductComm, Pseudofunctor.StrongTrans.isoMk_hom_as_app]
        change (𝟙 _ ≫ ((Ψ.app b).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _) = x.iso.hom
        simp only [Category.id_comp, Category.comp_id]
        change (𝟙 _ ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ 𝟙 _) = x.iso.hom
        simp
      have h_qττ : ∀ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj b,
          (p1.app b).toFunctor.map ((hττ.hom.as.app b).toNatTrans.app y) = 𝟙 _ := by
        intro y
        change (p1.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
        simp
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      erw [Cat.Hom₂.comp_app]
      change ((p1.app b).toFunctor.map ((eΨΦfst.hom.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _) =
        (𝟙 _ ≫ (((Ψ ≫ Φ).app b).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (p1.app b).toFunctor.map ((eΨΦsnd.hom.as.app b).toNatTrans.app x))
      rw [h_e1, h_e2, h_ΨΦiso]
      erw [h_qττ ((fstT.app b).toFunctor.obj x), h_qττ ((sndT.app b).toFunctor.obj x)]
      change (𝟙 _ ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _) = (𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ 𝟙 _)
      simp)
  have happ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, ((Φ.app b).toFunctor).IsEquivalence :=
    fun b => CategoryTheory.Functor.IsEquivalence.mk' (Ψ.app b).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hΦΨ.symm b))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hΨΦ b))
  let Xg : StackInGroupoids.{u} :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
      (X := TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct β α)
      (Y := TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct β α)
      (Z := F) q2 q2
  let Yg : StackInGroupoids.{u} :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
      (X := TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct α β)
      (Y := TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct α β)
      (Z := F) p1 p1
  let Φ' : Xg ⟶ Yg := Φ
  have hfib : StackInGroupoids.Hom.IsFiberwiseEquiv Φ' :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ').mpr fun T => happ ⟨op T⟩
  exact IsRepresentableWith.of_fiberwiseEquiv Φ' hfib IsProperHom
    (fun S => isProperHom_id S)

/-- Two successive swaps of the factors of a 2-fibre product are isomorphic to the identity. -/
@[blueprint "dmStacks_twoFiberProduct_swap_comp_swap"]
theorem dmStacks_twoFiberProduct_swap_comp_swap {F G H : SchPseudofunctor.{u}}
    (α : F ⟶ G) (β : H ⟶ G) :
    Nonempty (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β ≫
      TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} β α ≅
      𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)) := by
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk α β ?_ ?_ ?_⟩
  · exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} β α) ≪≫
      TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β ≪≫ (λ_ _).symm
  · exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} β α) ≪≫
      TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} α β ≪≫ (λ_ _).symm
  · ext b x
    change (α.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ (β.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the first projection is proper, via the proper diagonal of the swapped second projection. -/
@[blueprint "dmStacks_twoFibreProductFst_isProper_diagonal"]
theorem dmStacks_twoFibreProductFst_isProper_diagonal {B : Scheme.{u}} {X Y Z : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hg : IsProperMorphismDMStacks hZ hY g) :
    ∃ (δ : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left ≅
        𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left ≅
        𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor),
      eA.hom ▷ (StackOver.twoFibreProductFst p g).left =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left) (StackOver.twoFibreProductFst p g).left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left
          (StackOver.twoFibreProductFst p g).left) (StackOver.twoFibreProductFst p g).left).inv ≫
        eB.hom ▷ (StackOver.twoFibreProductFst p g).left ∧
      IsProperStack δ := by
  obtain ⟨δs, eAs, eBs, hcohs, hprops⟩ := pullback_proper_diagonal g p hZ hY hX hg
  let pL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gL : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let q := (StackOver.twoFibreProductFst p g).left
  let qs := (StackOver.twoFibreProductSnd g p).left
  let σ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pL gL
  let σ' := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} gL pL
  let hσσ' : σ ≫ σ' ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} pL gL) :=
    TauCeti.Stack.twoFiberProduct.isoMk pL gL
      (α_ σ σ' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) ≪≫
        Bicategory.whiskerLeftIso σ
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} gL pL) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} pL gL ≪≫
        (λ_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL)).symm)
      (α_ σ σ' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) ≪≫
        Bicategory.whiskerLeftIso σ
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} gL pL) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} pL gL ≪≫
        (λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL)).symm)
      (by
        ext b x
        change (pL.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ (gL.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
        simp)
  let fstqq := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let sndqq := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let fstqs := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qs qs
  let sndqs := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qs qs
  let θΦ : (fstqs ≫ σ') ≫ q ≅ (sndqs ≫ σ') ≫ q :=
    α_ fstqs σ' q ≪≫ Bicategory.whiskerLeftIso fstqs
      (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} gL pL) ≪≫
      twoFibreProductComm.{u, u + 1} qs qs ≪≫
      Bicategory.whiskerLeftIso sndqs
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} gL pL).symm ≪≫
      (α_ sndqs σ' q).symm
  let Φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q q (fstqs ≫ σ') (sndqs ≫ σ') θΦ
  let δ : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q q := σ ≫ δs ≫ Φ
  let eA : δ ≫ fstqq ≅ 𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor :=
    α_ σ (δs ≫ Φ) fstqq ≪≫
    Bicategory.whiskerLeftIso σ (α_ δs Φ fstqq) ≪≫
    Bicategory.whiskerLeftIso σ (Bicategory.whiskerLeftIso δs
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} q q (fstqs ≫ σ') (sndqs ≫ σ') θΦ)) ≪≫
    Bicategory.whiskerLeftIso σ (α_ δs fstqs σ').symm ≪≫
    Bicategory.whiskerLeftIso σ (Bicategory.whiskerRightIso eAs σ') ≪≫
    Bicategory.whiskerLeftIso σ (λ_ σ') ≪≫
    hσσ'
  let eB : δ ≫ sndqq ≅ 𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor :=
    α_ σ (δs ≫ Φ) sndqq ≪≫
    Bicategory.whiskerLeftIso σ (α_ δs Φ sndqq) ≪≫
    Bicategory.whiskerLeftIso σ (Bicategory.whiskerLeftIso δs
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} q q (fstqs ≫ σ') (sndqs ≫ σ') θΦ)) ≪≫
    Bicategory.whiskerLeftIso σ (α_ δs sndqs σ').symm ≪≫
    Bicategory.whiskerLeftIso σ (Bicategory.whiskerRightIso eBs σ') ≪≫
    Bicategory.whiskerLeftIso σ (λ_ σ') ≪≫
    hσσ'
  refine ⟨δ, eA, eB, ?_, ?_⟩
  · ext b x
    have hpt := congrArg (fun m => (m.as.app b).toNatTrans.app ((σ.app b).toFunctor.obj x)) hcohs
    simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app, Category.id_comp, Category.comp_id,
      twoFibreProductComm,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app] at hpt ⊢
    have h_eA : (eA.hom.as.app b).toNatTrans.app x =
        (σ'.app b).toFunctor.map ((eAs.hom.as.app b).toNatTrans.app
            ((σ.app b).toFunctor.obj x)) ≫
          (hσσ'.hom.as.app b).toNatTrans.app x := by
      simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, eA, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
        TauCeti.Stack.twoFiberProduct.liftCompFst, Pseudofunctor.StrongTrans.isoMk_hom_as_app]
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
    have h_eB : (eB.hom.as.app b).toNatTrans.app x =
        (σ'.app b).toFunctor.map ((eBs.hom.as.app b).toNatTrans.app
            ((σ.app b).toFunctor.obj x)) ≫
          (hσσ'.hom.as.app b).toNatTrans.app x := by
      simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, eB, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
        TauCeti.Stack.twoFiberProduct.liftCompSnd, Pseudofunctor.StrongTrans.isoMk_hom_as_app]
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
    have h_δiso : ((δ.app b).toFunctor.obj x).iso.hom =
        ((δs.app b).toFunctor.obj ((σ.app b).toFunctor.obj x)).iso.hom := by
      change (θΦ.hom.as.app b).toNatTrans.app ((δs.app b).toFunctor.obj
        ((σ.app b).toFunctor.obj x)) = _
      simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, θΦ, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app, Category.id_comp, Category.comp_id,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        TauCeti.Stack.twoFiberProduct.swapCompFst, TauCeti.Stack.twoFiberProduct.liftCompFst,
        twoFibreProductComm, Pseudofunctor.StrongTrans.isoMk_hom_as_app]
      erw [Category.id_comp, Category.comp_id, Category.comp_id]
    have h_qh : ((StackOver.twoFibreProductFst p g).left.app b).toFunctor.map
        ((hσσ'.hom.as.app b).toNatTrans.app x) = 𝟙 _ := by
      change ((StackOver.twoFibreProductFst p g).left.app b).toFunctor.map
        (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
      simp
    have h_qσ' : ∀ {u v : (TauCeti.Stack.twoFiberProduct.{u + 1, u} gL pL).obj b} (m : u ⟶ v),
        ((StackOver.twoFibreProductFst p g).left.app b).toFunctor.map
            ((σ'.app b).toFunctor.map m) =
          ((StackOver.twoFibreProductSnd g p).left.app b).toFunctor.map m :=
      fun m => rfl
    rw [h_eA, h_eB, h_δiso]
    simp only [CategoryTheory.Functor.map_comp, h_qh, h_qσ', Cat.associator_hom_app,
      CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp only [Cat.associator_hom_app, Cat.associator_inv_app, CategoryTheory.eqToHom_refl,
      Category.id_comp, Category.comp_id] at hpt
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    erw [Cat.associator_inv_app, Category.id_comp]
    erw [Category.id_comp, Category.id_comp] at hpt
    exact hpt
  · have hΦ : IsProperStack Φ :=
      dmStacks_twoFiberProduct_swapSelf_isProperStack_groupoid pL gL
    have hδΦ : IsProperStack (δs ≫ Φ) := isProperStack_comp δs Φ hprops hΦ
    haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, ((σ.app a).toFunctor).IsEquivalence :=
      fun a => inferInstanceAs (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pL gL).app a).toFunctor.IsEquivalence)
    have hpre := IsRepresentableWith.comp_equivalence σ.equivalenceOfIsEquivalence hδΦ
    exact hpre

/-- The first projection is universally closed when the second morphism in the product is proper. -/
@[blueprint "dmStacks_twoFibreProductFst_isProper_closed"]
theorem dmStacks_twoFibreProductFst_isProper_closed {B : Scheme.{u}} {X Y Z : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hg : IsProperMorphismDMStacks hZ hY g) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) X.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (StackOver.twoFibreProductFst p g).left t')
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductFst p g).left t'))) := by
  intro T t'
  obtain ⟨e, he⟩ := dmStacks_twoFibreProductFst_swap_points p g T t'
  have hclosed := pullback_proper_closed g p hZ hY hX hg T t'
  rw [he]
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (StackOver.twoFibreProductFst p g).left t')) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (StackOver.twoFibreProductSnd g p).left t')) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  exact hclosed.comp e.isClosedMap

end HodgeAtoms.Stack

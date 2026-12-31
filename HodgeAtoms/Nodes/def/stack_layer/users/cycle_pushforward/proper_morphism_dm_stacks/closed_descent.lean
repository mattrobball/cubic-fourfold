module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_two_fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

/-! # Closedness on stack points descends along a locally liftable chart -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The point map of the morphism of scheme stacks induced by a flat surjective morphism locally of
finite presentation is open and surjective. -/
private theorem isOpenMap_surjective_stackPointsMap_schemeStackMap {W T : Scheme.{u}} (g : W ⟶ T)
    [Flat g] [LocallyOfFinitePresentation g] [Surjective g] :
    @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack W))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
        (stackPointsMap (HodgeAtoms.schemeStackMap g)) ∧
      Function.Surjective (stackPointsMap (HodgeAtoms.schemeStackMap g)) := by
  let e : ∀ U : Scheme.{u}, U → StackPoints (schemeStack U) := fun U =>
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hsq : ∀ w : W, stackPointsMap (HodgeAtoms.schemeStackMap g) (e W w) = e T (g w) := by
    intro w
    refine (stackPointsMap_ofScheme_comp
      (Pseudofunctor.StrongTrans.id (schemeStack W).toSchPseudofunctor)
      (HodgeAtoms.schemeStackMap g) w).trans ?_
    have h1 : ((HodgeAtoms.schemeStackMap g).app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨g⟩⟩) := by
      refine (HodgeAtoms.Stack.schemeStackMap_app_obj_point g (b := op W) (𝟙 W)).trans ?_
      exact congrArg (fun f : W ⟶ T => (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨f⟩⟩))
        (Category.id_comp g)
    have h2 := StackPoints.ofObj_app_schemeMap
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) g w
    refine Eq.trans ?_ h2
    exact congrArg (fun x => StackPoints.ofObj (X := schemeStack T) x w) h1
  have hW := isHomeomorph_stackPointsOfScheme_id W
  have hT := isHomeomorph_stackPointsOfScheme_id T
  let τ : ∀ M : StackInGroupoids.{u}, TopologicalSpace (StackPoints M) := fun M =>
    dmFiniteTypeProperStacks.pointsTopology M
  constructor
  · intro V hV
    have himage : stackPointsMap (HodgeAtoms.schemeStackMap g) '' V =
        e T '' (g '' (e W ⁻¹' V)) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨w, rfl⟩ := hW.surjective x
        exact ⟨g w, ⟨w, hx, rfl⟩, (hsq w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨e W w, hw, hsq w⟩
    rw [himage]
    exact hT.isOpenMap _ (g.isOpenMap _ (hV.preimage hW.continuous))
  · intro p
    obtain ⟨t, rfl⟩ := hT.surjective p
    obtain ⟨w, rfl⟩ := g.surjective t
    exact ⟨e W w, hsq w⟩

/-- A fibrewise equivalence of stacks is surjective on stack points. -/
private theorem stackPointsMap_surjective_of_app_isEquivalence {X Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom X Y)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) :
    Function.Surjective (stackPointsMap e) := by
  intro p
  obtain ⟨⟨S, hS, x⟩, hx⟩ := StackPoints.exists_rep (show StackPoints Y from p)
  have := he (op S)
  let y := (e.app ⟨op S⟩).toFunctor.objPreimage x
  let i := (e.app ⟨op S⟩).toFunctor.objObjPreimageIso x
  refine ⟨StackPoints.mk ⟨S, hS, y⟩, ?_⟩
  have h1 : stackPointsMap e (StackPoints.mk ⟨S, hS, y⟩) =
      StackPoints.mk ⟨S, hS, (e.app ⟨op S⟩).toFunctor.obj y⟩ := by
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact stackPointsMap_mk e S hS y
  refine h1.trans (Eq.trans ?_ hx)
  exact StackPoints.mk_eq_of_pullback_iso hS hS hS (𝟙 S) (𝟙 S)
    ((Y.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso i)

/-- Let `j : X ⟶ Y` be the base change of `q : A ⟶ B` along a locally liftable `tY : Y ⟶ B`, and
let `m : M ⟶ N` be a base change of `q`. If every base change of `j` to a scheme is closed on stack
points, so is every base change of `m` to a scheme. -/
@[blueprint "proper_morphism_dm_stacks_closed_descent"]
theorem isClosedMap_stackPointsMap_snd_of_locallyLiftable
    {X Y A B M N : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom X A} {j : StackInGroupoids.Hom X Y}
    {q : StackInGroupoids.Hom A B} {tY : StackInGroupoids.Hom Y B}
    (h₁ : IsTwoCartesian k j q tY)
    (hlift : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((tY.app ⟨op W⟩).toFunctor.obj y ≅
            (B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b))
    {m : StackInGroupoids.Hom M N} {a : StackInGroupoids.Hom M A} {b : StackInGroupoids.Hom N B}
    (h₂ : IsTwoCartesian m a b q)
    (hj : ∀ (W : Scheme.{u}) (w : StackInGroupoids.Hom (schemeStack W) Y),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (stackPointsMap (X := twoFibreProductStack j w) (Y := schemeStack W)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j w)))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) N) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _)
      (stackPointsMap (X := twoFibreProductStack m t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m t)) := by
  have := B.isGroupoid
  -- A cover of `T` over which the chart lifts.
  let s : StackInGroupoids.Hom (schemeStack T) B := t.vcomp b
  obtain ⟨W, g, hflat, hlfp, hsurj, y₀, ⟨e₀⟩⟩ :=
    hlift T ((Pseudofunctor.yonedaEvaluation.{u + 1} B.toSchPseudofunctor T).obj s)
  have := hflat
  have := hlfp
  have := hsurj
  obtain ⟨w, ⟨θ⟩⟩ : ∃ w : StackInGroupoids.Hom (schemeStack W) Y, Nonempty (
      @Iso ((schemeStack W).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (w.vcomp tY) ((HodgeAtoms.schemeStackMap g).vcomp s)) := by
    let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor W
    refine ⟨E.inverse.obj y₀,
      ⟨(Pseudofunctor.yonedaEquiv.{u + 1} B.toSchPseudofunctor W).functor.preimageIso ?_⟩⟩
    refine (show _ ≅ (tY.app ⟨op W⟩).toFunctor.obj y₀ from
      (tY.app ⟨op W⟩).toFunctor.mapIso (E.counitIso.app y₀)) ≪≫ e₀ ≪≫ ?_
    refine ((Cat.Hom.toNatIso (s.naturality g.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))).symm ≪≫
      eqToIso (congrArg (s.app ⟨op W⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    change g ≫ 𝟙 T = 𝟙 W ≫ g
    rw [Category.comp_id, Category.id_comp]
  -- The base changes over `T` and over `W`.
  let pT : StackInGroupoids.Hom (twoFibreProductStack m t) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m t
  let fT : StackInGroupoids.Hom (twoFibreProductStack m t) M :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t
  let h := HodgeAtoms.schemeStackMap g
  let G := twoFibreProductStack pT h
  let G1 : StackInGroupoids.Hom G (twoFibreProductStack m t) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pT h
  let G2 : StackInGroupoids.Hom G (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pT h
  let pW : StackInGroupoids.Hom (twoFibreProductStack j w) (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j w
  let fW : StackInGroupoids.Hom (twoFibreProductStack j w) X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j w
  have sqW : IsTwoCartesian (fW.vcomp k) pW q (w.vcomp tY) :=
    isTwoCartesian_paste_left (A' := twoFibreProductStack j w) h₁
      (stackTwoFibreProductCartesianCell_isTwoCartesian j w) rfl rfl
  have sqT : IsTwoCartesian (fT.vcomp a) pT q (t.vcomp b) :=
    isTwoCartesian_paste_left (A' := twoFibreProductStack m t) (isTwoCartesian_swap h₂)
      (stackTwoFibreProductCartesianCell_isTwoCartesian m t) rfl rfl
  have sqG : IsTwoCartesian (G1.vcomp (fT.vcomp a)) G2 q (h.vcomp s) :=
    isTwoCartesian_paste_left (A' := G) sqT
      (stackTwoFibreProductCartesianCell_isTwoCartesian pT h) rfl rfl
  have sqG' : IsTwoCartesian (G1.vcomp (fT.vcomp a)) G2 q (w.vcomp tY) :=
    isTwoCartesian_of_iso_top_bot (Iso.refl _) θ.symm sqG
  obtain ⟨e, he, ⟨i, hi⟩, -⟩ := exists_apex_equivalence_both_edges sqW sqG'
  let φ : StackInGroupoids.Hom (twoFibreProductStack j w) (twoFibreProductStack m t) :=
    e.vcomp G1
  -- Point maps.
  have hsquare : ∀ c, stackPointsMap pT (stackPointsMap φ c) =
      stackPointsMap h (stackPointsMap pW c) := by
    intro c
    have h1 : stackPointsMap G1 ∘ stackPointsMap e = stackPointsMap φ :=
      stackPointsMap_comp_of_iso e G1 φ (Iso.refl _)
    have h2 : stackPointsMap h ∘ stackPointsMap G2 = stackPointsMap (G1.vcomp pT) :=
      stackPointsMap_comp_of_iso G2 h (G1.vcomp pT)
        (TauCeti.Stack.twoFiberProduct.iso pT h).symm
    have h3 : stackPointsMap pT ∘ stackPointsMap G1 = stackPointsMap (G1.vcomp pT) :=
      stackPointsMap_comp_of_iso G1 pT (G1.vcomp pT) (Iso.refl _)
    have h4 : stackPointsMap G2 ∘ stackPointsMap e = stackPointsMap pW :=
      stackPointsMap_comp_of_iso e G2 pW
        (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun g => i.naturality g))
    rw [← congrFun h1 c, ← congrFun h4 c]
    exact (congrFun h3 _).trans (congrFun h2 _).symm
  have hlifting : ∀ a₀ c₀, stackPointsMap pT a₀ = stackPointsMap h c₀ →
      ∃ c, stackPointsMap φ c = a₀ ∧ stackPointsMap pW c = c₀ := by
    intro a₀ c₀ hac
    obtain ⟨r, hr1, hr2⟩ := exists_twoFiberProduct_point pT h a₀ c₀ hac
    obtain ⟨c, hc⟩ := stackPointsMap_surjective_of_app_isEquivalence e he r
    have h1 : stackPointsMap G1 ∘ stackPointsMap e = stackPointsMap φ :=
      stackPointsMap_comp_of_iso e G1 φ (Iso.refl _)
    have h4 : stackPointsMap G2 ∘ stackPointsMap e = stackPointsMap pW :=
      stackPointsMap_comp_of_iso e G2 pW
        (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun g => i.naturality g))
    refine ⟨c, ?_, ?_⟩
    · rw [← congrFun h1 c, Function.comp_apply, hc]
      exact hr1
    · rw [← congrFun h4 c, Function.comp_apply, hc]
      exact hr2
  -- Continuity of point maps.
  have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap φ) := by
    have hchoose : Classical.choose (points_map_continuous φ) = stackPointsMap φ := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous φ)).2 p
    rw [← hchoose]
    exact (Classical.choose_spec (points_map_continuous φ)).1
  obtain ⟨hopen, hsurjective⟩ := isOpenMap_surjective_stackPointsMap_schemeStackMap g
  have hclosed := hj W w
  let τ : ∀ Z : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points Z) :=
    dmFiniteTypeProperStacks.pointsTopology
  intro C hC
  have hpre : stackPointsMap h ⁻¹' (stackPointsMap pT '' C) =
      stackPointsMap pW '' (stackPointsMap φ ⁻¹' C) := by
    ext c₀
    constructor
    · rintro ⟨a₀, ha₀, heq⟩
      obtain ⟨c, hc1, hc2⟩ := hlifting a₀ c₀ heq
      exact ⟨c, by show stackPointsMap φ c ∈ C; rw [hc1]; exact ha₀, hc2⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨stackPointsMap φ c, hc, hsquare c⟩
  have hpreClosed : IsClosed (stackPointsMap h ⁻¹' (stackPointsMap pT '' C)) := by
    rw [hpre]
    exact hclosed _ (hC.preimage hcont)
  rw [← isOpen_compl_iff]
  have hcompl : (stackPointsMap pT '' C)ᶜ =
      stackPointsMap h '' (stackPointsMap h ⁻¹' (stackPointsMap pT '' C))ᶜ := by
    rw [← Set.preimage_compl]
    exact (Set.image_preimage_eq _ hsurjective).symm
  rw [hcompl]
  exact hopen _ hpreClosed.isOpen_compl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.closed_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_two_fibre_product_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import Mathlib.AlgebraicGeometry.Morphisms.Proper

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Build a strong transformation from any stack pseudofunctor into a represented scheme stack
from an object-level map that is invariant under fibre morphisms and commutes with pullbacks. -/
def strongTransToSchemeStack {F : SchPseudofunctor.{0}} {Z : Scheme.{0}}
    (objFun : ∀ (T : Scheme.{0}), F.obj ⟨op T⟩ → (T ⟶ Z))
    (map_eq : ∀ {T : Scheme.{0}} {x y : F.obj ⟨op T⟩}, (x ⟶ y) → objFun T x = objFun T y)
    (pull_eq : ∀ {T' T : Scheme.{0}} (f : T' ⟶ T) (x : F.obj ⟨op T⟩),
      objFun T' ((F.map f.op.toLoc).toFunctor.obj x) = f ≫ objFun T x) :
    F ⟶ (schemeStack Z).toSchPseudofunctor where
  app U :=
    Cat.Hom.ofFunctor
      { obj := fun x => (⟨⟨objFun U.as.unop x⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj U)
        map := fun α => homOfEq (yoneda.obj Z) (map_eq α)
        map_id := fun x =>
          Subsingleton.elim (α := Discrete.mk (objFun U.as.unop x) ⟶ Discrete.mk (objFun U.as.unop x)) _ _
        map_comp := fun {x y z} _ _ =>
          Subsingleton.elim (α := Discrete.mk (objFun U.as.unop x) ⟶ Discrete.mk (objFun U.as.unop z)) _ _ }
  naturality {U V} f :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        { hom := homOfEq (yoneda.obj Z) (pull_eq f.as.unop x)
          inv := homOfEq (yoneda.obj Z) (pull_eq f.as.unop x).symm
          hom_inv_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
          inv_hom_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ })
      (fun _ => Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _))
  naturality_naturality {_ _} _ _ _ := by
    apply Cat.Hom₂.ext; ext x; exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
  naturality_id _ := by
    apply Cat.Hom₂.ext; ext x; exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext; ext x; exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _

/-- Continuity of `stackPointsMap φ` with respect to `dmFiniteTypeProperStacks.pointsTopology`. -/
private theorem stackPointsMap_continuous {X Y : StackInGroupoids.{0}}
    (φ : StackInGroupoids.Hom X Y) :
    @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) (stackPointsMap φ) := by
  have hchoose : Classical.choose (points_map_continuous φ) = stackPointsMap φ := by
    rw [pointsMaps_choose_eq]
    funext x
    induction x using Quot.ind with
    | _ p =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous φ)).2 p
  rw [← hchoose]
  exact (Classical.choose_spec (points_map_continuous φ)).1

/-- A fibrewise equivalence of stacks is surjective on stack points. -/
private theorem stackPointsMap_surj_of_equiv {X Y : StackInGroupoids.{0}}
    (e : StackInGroupoids.Hom X Y)
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) :
    Function.Surjective (stackPointsMap e) := by
  intro p
  obtain ⟨⟨T, hT, x⟩, hx⟩ := StackPoints.exists_rep (show StackPoints Y from p)
  have _ := he (op T)
  let y := (e.app ⟨op T⟩).toFunctor.objPreimage x
  let i := (e.app ⟨op T⟩).toFunctor.objObjPreimageIso x
  refine ⟨StackPoints.mk ⟨T, hT, y⟩, ?_⟩
  have h1 : stackPointsMap e (StackPoints.mk ⟨T, hT, y⟩) =
      StackPoints.mk ⟨T, hT, (e.app ⟨op T⟩).toFunctor.obj y⟩ :=
    stackPointsMap_mk e T hT y
  refine h1.trans (Eq.trans ?_ hx)
  exact StackPoints.mk_eq_of_pullback_iso hT hT hT (𝟙 T) (𝟙 T)
    ((Y.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.mapIso i)

/-- The canonical unit map `Spec ℂ ⟶ BG` from `stackActionQuotient_unit_isTwoCartesian` is
fppf-locally liftable: every `G`-torsor over `T` trivializes after pulling back along itself. -/
private theorem unit_to_BG_locallyLiftable (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{0}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (T : Scheme.{0})
    (b : (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (W : Scheme.{0}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
      ∃ y : (schemeStack S).toSchPseudofunctor.obj ⟨op W⟩,
        Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
          ((quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b) := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  rcases b with ⟨b₁, hb₁⟩
  change b₁.base.left = T at hb₁
  subst hb₁
  let Q := b₁.fiber
  let W : Scheme.{0} := Q.E.left
  let g : W ⟶ b₁.base.left := Q.π.left
  have _ : Flat Q.π.left := Q.isTorsor.isFlat
  have _ : LocallyOfFinitePresentation Q.π.left := Q.isTorsor.locallyOfFinitePresentation
  have _ : Surjective Q.π.left := Q.isTorsor.isSurjective
  have hgFlat : Flat g := inferInstance
  have hgLfp : LocallyOfFinitePresentation g := inferInstance
  have hgSurj : Surjective g := inferInstance
  let y : (schemeStack S).toSchPseudofunctor.obj ⟨op W⟩ := ⟨⟨Q.E.hom⟩⟩
  refine ⟨W, g, hgFlat, hgLfp, hgSurj, y, ?_⟩
  let a₁ : (totalProj H).Fiber W := (t.app ⟨op W⟩).toFunctor.obj y
  let a₂ : (totalProj H).Fiber W :=
    ((quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ⟨b₁, rfl⟩
  -- Identify `a₁.1` with `(trivialTorsorFunctor G).obj Q.E` over `W`.
  obtain ⟨e₁, h₁, he₁⟩ := ht W Q.E.hom
  change (totalProj H).map e₁.hom = eqToHom h₁ at he₁
  -- Identify `a₂.1` with `(trivialTorsorFunctor G).obj Q.E` over `W` via the diagonal section.
  let c₂ : H.CoGrothendieck := a₂.1
  have hQeq : c₂.base = Q.E := by
    have hg_hom : g ≫ SliceExtension.g (F := H) ⟨b₁, rfl⟩ = Q.E.hom := Q.π.w
    change Over.mk (g ≫ SliceExtension.g (F := H) ⟨b₁, rfl⟩) = Q.E
    exact congrArg Over.mk hg_hom
  -- In `a₂.1`, the fibre is the pullback of `Q` along `Q.π`, which has the diagonal section.
  let cart : a₂.1 ⟶ b₁ :=
    (sliceExtensionTotalComparison H).map
      (⟨g, 𝟙 a₂⟩ : (⟨W, a₂⟩ : (sliceExtension H).CoGrothendieck) ⟶ ⟨b₁.base.left, ⟨b₁, rfl⟩⟩)
  have hsq := torsorTotalSpaceCartesianSquare G cart
  have hbase : cart.base = eqToHom hQeq ≫ Q.π := by
    apply Over.OverMorphism.ext
    have hbl := sliceExtensionTotalComparison_map_base_left H
      (⟨g, 𝟙 a₂⟩ : (⟨W, a₂⟩ : (sliceExtension H).CoGrothendieck) ⟶ ⟨b₁.base.left, ⟨b₁, rfl⟩⟩)
    change eqToHom a₂.2.symm ≫ cart.base.left ≫ eqToHom rfl = g at hbl
    simp only [Category.id_comp, eqToHom_refl, Category.comp_id] at hbl
    rw [hbl, Over.comp_left, Over.eqToHom_left]
    simp [g]
  let s_pull : c₂.base ⟶ c₂.fiber.E :=
    hsq.lift (eqToHom hQeq) (𝟙 c₂.base) (by rw [Category.id_comp, hbase])
  have hs_pull : s_pull ≫ c₂.fiber.π = 𝟙 c₂.base := hsq.lift_snd _ _ _
  obtain ⟨e₂, h₂, he₂⟩ := trivialTorsorFunctor_iso_of_section (G := G) c₂.fiber s_pull hs_pull
  let eMid : (trivialTorsorFunctor G).obj Q.E ≅ (trivialTorsorFunctor G).obj c₂.base :=
    (trivialTorsorFunctor G).mapIso (eqToIso hQeq.symm)
  let eTot : a₁.1 ≅ a₂.1 := e₁ ≪≫ eMid ≪≫ e₂
  have hLift : (totalProj H).IsHomLift (𝟙 W) eTot.hom := by
    apply CategoryTheory.IsHomLift.of_fac' (p := totalProj H) (𝟙 W) eTot.hom a₁.2 a₂.2
    rw [Category.id_comp, eqToHom_trans]
    have hcomp : (totalProj H).map eTot.hom =
        (totalProj H).map e₁.hom ≫ (totalProj H).map eMid.hom ≫ (totalProj H).map e₂.hom := by
      dsimp only [eTot, Iso.trans_hom]
      rw [Functor.map_comp, Functor.map_comp]
    rw [hcomp, he₁]
    have hm1 : (totalProj H).map eMid.hom =
        eqToHom (congrArg (fun Z => (totalProj H).obj ((trivialTorsorFunctor G).obj Z)) hQeq.symm) := by
      dsimp only [eMid, Functor.mapIso_hom, eqToIso.hom]
      rw [eqToHom_map, eqToHom_map]
    have hm2 : (totalProj H).map e₂.hom = eqToHom (congrArg Over.left h₂) := by
      change (Over.forget S).map ((Pseudofunctor.CoGrothendieck.forget H).map e₂.hom) = _
      rw [he₂, eqToHom_map]
    rw [hm1, hm2, eqToHom_trans, eqToHom_trans]
  have : (totalProj H).IsHomLift (Iso.refl W).hom eTot.hom := hLift
  have hLiftInv : (totalProj H).IsHomLift (𝟙 W) eTot.inv :=
    CategoryTheory.IsHomLift.inv_lift_inv (p := totalProj H) (Iso.refl W) eTot
  exact ⟨{
    hom := ⟨eTot.hom, hLift⟩
    inv := ⟨eTot.inv, hLiftInv⟩
    hom_inv_id := Functor.Fiber.hom_ext eTot.hom_inv_id
    inv_hom_id := Functor.Fiber.hom_ext eTot.inv_hom_id }⟩

/-- If `X` is a proper stack over `Spec ℂ` with an action of `GTor(r)` and `a` is a stable pair
whose quotient `B` is proper over `Spec ℂ`, then the mixed space `a.mixed q` is a proper stack
over `Spec ℂ`. -/
theorem mixed_isProperStack_of_isProperStack {r : ℕ} {v d : ℤ}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) X.val)
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget (GTor(r)) X A)))
    (hXproper : dmFiniteTypeProperStacks.IsProperStack
      (StackOver.ofSlice X.val X.property.1 X.property.2))
    [IsProper a.pair.quotient.hom] :
    dmFiniteTypeProperStacks.IsProperStack (a.mixed (stackActionQuotientForget (GTor(r)) X A)) := by
  let G := GTor(r)
  let q := stackActionQuotientForget G X A
  let M := a.mixed q
  let B := a.pair.quotient
  let bM : StackOver.Hom M (Rep B) := StackOver.twoFibreProductSnd q a.classifying
  refine ⟨hM.2.2, hM.2.1, fun T => ?_⟩
  rcases T with ⟨T₀, ⟨⟩, fT⟩
  let T : Over S := Over.mk fT
  -- Step 1: Every base change of `bM : M ⟶ Rep B` to a scheme is closed on `StackPoints`.
  have hbM_closed : ∀ (W : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack W) (Rep B).X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (stackPointsMap (X := twoFibreProductStack bM.left w) (Y := schemeStack W)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} bM.left w)) := by
    obtain ⟨k, t, hsq, ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
    have hj : ∀ (W : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack W) (schemeStack S)),
        @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
          (dmFiniteTypeProperStacks.pointsTopology _)
          (stackPointsMap
            (X := twoFibreProductStack (StackOver.ofSlice X.val X.property.1 X.property.2).toBase w)
            (Y := schemeStack W)
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (StackOver.ofSlice X.val X.property.1 X.property.2).toBase w)) := by
      intro W w
      have hchoose : Classical.choose (points_map_continuous
          (X := twoFibreProductStack (StackOver.ofSlice X.val X.property.1 X.property.2).toBase w)
          (Y := schemeStack W)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (StackOver.ofSlice X.val X.property.1 X.property.2).toBase w)) =
          stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (StackOver.ofSlice X.val X.property.1 X.property.2).toBase w) := by
        rw [pointsMaps_choose_eq]
        funext x
        induction x using Quot.ind with
        | _ p =>
          rw [stackPointsMap_mk]
          exact (Classical.choose_spec (stackPoints_map_continuous _)).2 p
      rw [← hchoose]
      exact universallyClosedStack_twoFibreProductSnd_isClosedMap hXproper.2.2 W w
    exact isClosedMap_stackPointsMap_snd_of_locallyLiftable hsq
      (unit_to_BG_locallyLiftable G t ht)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian q.left a.classifying.left))
      hj
  -- Step 2: Factor `M ×_S T ⟶ T` through `M ×_B (B ×_S T) ⟶ B ×_S T ⟶ T`.
  let PBT : Scheme.{0} := pullback B.hom T.hom
  let p₁ : PBT ⟶ B.left := pullback.fst B.hom T.hom
  let p₂ : PBT ⟶ T.left := pullback.snd B.hom T.hom
  have _ : IsProper p₂ := MorphismProperty.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback B.hom T.hom) inferInstance
  have hp₂_closed : IsClosedMap p₂.base :=
    (inferInstance : UniversallyClosed p₂).universally_isClosedMap
      (𝟙 PBT) (𝟙 T.left) p₂ IsPullback.of_id_snd
  have hscheme_sq : IsTwoCartesian (schemeStackMap p₁) (schemeStackMap p₂)
      (schemeStackMap B.hom) (schemeStackMap T.hom) := by
    have hpb := IsPullback.of_hasPullback B.hom T.hom
    have hcomm_eq : (schemeStackMap p₁).vcomp (schemeStackMap B.hom) =
        (schemeStackMap p₂).vcomp (schemeStackMap T.hom) := by
      rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hpb.w]
    refine ⟨{
      isGroupoidValued_source := (schemeStack B.left).isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack T.left).isGroupoid
      apex := (schemeStack PBT).toSchPseudofunctor
      fst := schemeStackMap p₁
      snd := schemeStackMap p₂
      comm := eqToIso hcomm_eq
      isEquivalence := fun U => by
        have hsub : ∀ {α : Type} {a b : ULift.{1} (Discrete α)} (f g : a ⟶ b), f = g :=
          fun {_ a b} f g => Subsingleton.elim (α := a.down ⟶ b.down) f g
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨fun {x y} f₁ f₂ _ => hsub f₁ f₂⟩
        · refine ⟨fun {x y} g => ?_⟩
          have h1 : x.down.as ≫ p₁ = y.down.as ≫ p₁ :=
            hom_eq (yoneda.obj B.left) g.fst
          have h2 : x.down.as ≫ p₂ = y.down.as ≫ p₂ :=
            hom_eq (yoneda.obj T.left) g.snd
          have hxy : x = y := by
            rcases x with ⟨⟨fx⟩⟩; rcases y with ⟨⟨fy⟩⟩
            congr 2
            exact hpb.hom_ext h1 h2
          subst hxy
          exact ⟨𝟙 _, by ext <;> exact hsub _ _⟩
        · refine ⟨fun c => ?_⟩
          let fb : U.unop ⟶ B.left := c.fst.down.as
          let ft : U.unop ⟶ T.left := c.snd.down.as
          have hcomm : fb ≫ B.hom = ft ≫ T.hom := hom_eq (yoneda.obj S) c.iso.hom
          let hlift : U.unop ⟶ PBT := hpb.lift fb ft hcomm
          refine ⟨⟨⟨hlift⟩⟩, ⟨?_⟩⟩
          refine
            { hom :=
                { fst := homOfEq (yoneda.obj B.left) (hpb.lift_fst fb ft hcomm)
                  snd := homOfEq (yoneda.obj T.left) (hpb.lift_snd fb ft hcomm)
                  w := hsub _ _ }
              inv :=
                { fst := homOfEq (yoneda.obj B.left) (hpb.lift_fst fb ft hcomm).symm
                  snd := homOfEq (yoneda.obj T.left) (hpb.lift_snd fb ft hcomm).symm
                  w := hsub _ _ }
              hom_inv_id := by ext <;> exact hsub _ _
              inv_hom_id := by ext <;> exact hsub _ _ } }, rfl, HEq.rfl, HEq.rfl⟩
  -- Paste `M ×_B PBT` over `PBT` with `PBT` over `T`.
  let MT := twoFibreProductStack M.toBase (schemeStackMap T.hom)
  let MP := twoFibreProductStack bM.left (schemeStackMap p₁)
  let pr₁ : StackInGroupoids.Hom MP (schemeStack PBT) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} bM.left (schemeStackMap p₁)
  let prM : StackInGroupoids.Hom MP M.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} bM.left (schemeStackMap p₁)
  have hMtoBase : bM.left.vcomp (schemeStackMap B.hom) = M.toBase := bM.w
  have hsq₁ : IsTwoCartesian prM (pr₁.vcomp (schemeStackMap p₂)) M.toBase (schemeStackMap T.hom) := by
    have hpaste := isTwoCartesian_paste_left (A' := MP)
      (isTwoCartesian_swap hscheme_sq)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian bM.left (schemeStackMap p₁)))
      rfl rfl
    exact isTwoCartesian_swap
      (isTwoCartesian_of_iso_top_bot (Iso.refl _) (eqToIso hMtoBase) hpaste)
  have hsq₂ := stackTwoFibreProductCartesianCell_isTwoCartesian M.toBase (schemeStackMap T.hom)
  obtain ⟨e, he, ⟨i, hi⟩, -⟩ := exists_apex_equivalence_both_edges hsq₁ hsq₂
  have hcomm_pts : stackPointsMap
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap T.hom)) ∘
      stackPointsMap e =
      stackPointsMap (schemeStackMap p₂) ∘ stackPointsMap pr₁ := by
    have h1 : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap T.hom)) ∘
        stackPointsMap e = stackPointsMap (pr₁.vcomp (schemeStackMap p₂)) :=
      stackPointsMap_comp_of_iso e _ _
        (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun f => i.naturality f))
    rw [h1]
    funext z
    exact stackPointsMap_vcomp_apply pr₁ (schemeStackMap p₂) z
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack PBT)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack PBT)
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left)
  let : TopologicalSpace (dmFiniteTypeProperStacks.points MP) :=
    dmFiniteTypeProperStacks.pointsTopology MP
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack M.toBase (schemeStackMap fT))) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack M.toBase (schemeStackMap fT))
  let : TopologicalSpace (dmFiniteTypeProperStacks.points MT) :=
    dmFiniteTypeProperStacks.pointsTopology MT
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace (AlgSpace.ofScheme.obj T₀))) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace (AlgSpace.ofScheme.obj T₀))
  let : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints M T) :=
    dmFiniteTypeProperStacks.baseChangePointsTopology M T
  have hp₂_stack_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack PBT))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left))
      (stackPointsMap (schemeStackMap p₂)) := by
    let eP := (isHomeomorph_stackPointsOfScheme_id PBT).homeomorph
    let eT := (isHomeomorph_stackPointsOfScheme_id T.left).homeomorph
    have hconj : stackPointsMap (schemeStackMap p₂) = eT ∘ p₂.base ∘ eP.symm := by
      funext x
      obtain ⟨w, rfl⟩ := eP.surjective x
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      change stackPointsMap (schemeStackMap p₂)
        (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack PBT).toSchPseudofunctor) w) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) (p₂.base w)
      refine (stackPointsMap_ofScheme_comp _ (schemeStackMap p₂) w).trans ?_
      have h1 : ((schemeStackMap p₂).app ⟨op PBT⟩).toFunctor.obj
          (show ULift.{1} (Discrete (PBT ⟶ PBT)) from ⟨⟨𝟙 PBT⟩⟩) =
          (show ULift.{1} (Discrete (PBT ⟶ T.left)) from ⟨⟨p₂⟩⟩) := by
        refine (schemeStackMap_app_obj_point p₂ (b := op PBT) (𝟙 PBT)).trans ?_
        exact congrArg (fun f : PBT ⟶ T.left => (show ULift.{1} (Discrete (PBT ⟶ T.left)) from ⟨⟨f⟩⟩))
          (Category.id_comp p₂)
      have h2 := StackPoints.ofObj_app_schemeMap
        (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) p₂ w
      refine Eq.trans ?_ h2
      exact congrArg (fun z => StackPoints.ofObj (X := schemeStack T.left) z w) h1
    rw [hconj]
    exact eT.isClosedMap.comp (hp₂_closed.comp eP.symm.isClosedMap)
  have hMT_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology MT)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left))
      (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap T.hom))) := by
    intro C hC
    have hpre : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap T.hom)) '' C =
        (stackPointsMap (schemeStackMap p₂) ∘ stackPointsMap pr₁) '' (stackPointsMap e ⁻¹' C) := by
      rw [← hcomm_pts, Set.image_comp, Set.image_preimage_eq C (stackPointsMap_surj_of_equiv e he)]
    rw [hpre]
    exact (hp₂_stack_closed.comp (hbM_closed PBT (schemeStackMap p₁))) _
      (hC.preimage (stackPointsMap_continuous e))
  -- Translate from `stackPointsMap` on `MT` back to `baseChangePointsProjection M T`.
  obtain ⟨eBC, hchoose, hcommBC⟩ := baseChangePoints_homeomorph_twoFibreProduct M T₀ fT
  let j := Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T₀))
  let jT := (isHomeomorph_stackPointsOfScheme_id T₀).homeomorph
  have hproj_eq : dmFiniteTypeProperStacks.baseChangePointsProjection M T =
      j.symm ∘ stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap fT)) ∘
        eBC := by
    funext z
    have h := congrFun hcommBC z
    rw [hchoose] at h
    have h1 := jT.symm.injective h
    exact (j.symm_apply_apply _).symm.trans (congrArg j.symm h1).symm
  change @IsClosedMap _ _ (dmFiniteTypeProperStacks.baseChangePointsTopology M T) _
    (dmFiniteTypeProperStacks.baseChangePointsProjection M T)
  rw [hproj_eq]
  exact j.symm.isClosedMap.comp (hMT_closed.comp eBC.isClosedMap)

/-- Given an equivalence `yr : a.mixed z ⟶ Rep Y` commuting with the projection to `B` and
assuming `B` is proper over `Spec ℂ`, there exists a proper mixed evaluation product
`ev : a.mixed m ⟶ Rep (∏_B Y)` satisfying `IsStableMapMixedEvaluationProduct`. -/
theorem exists_stableMapMixedEvaluationProduct_of_yr
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    [IsProper a.pair.quotient.hom]
    (Y : Over a.pair.quotient.left)
    (hM : IsSeparatedDMFiniteType
      (a.mixed (stackActionQuotientForget (GTor(r))
        (stableMapEquivariantChowStack X T hT n β ρ).stack
        (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (hP : IsSeparatedDMFiniteType (Rep ((Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y))))
    (yr : StackOver.Hom
      (a.mixed (stackActionQuotientForget (GTor(r))
        (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hyr_equiv : ∀ V, ((yr.left.app V).toFunctor).IsEquivalence)
    (hyr_base : yr.left.vcomp (schemeStackMap Y.hom) =
      (StackOver.twoFibreProductSnd
        (stackActionQuotientForget (GTor(r))
          (schemeActionEquivariantChowStack T X.over ρ).stack
          (schemeActionEquivariantChowStack T X.over ρ).action)
        a.classifying).left.vcomp
        (Pseudofunctor.StrongTrans.id (Rep a.pair.quotient).X.toSchPseudofunctor)) :
    let G := GTor(r)
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let m := stackActionQuotientForget G M.stack M.action
    let P := ∏ᶜ fun _ : Fin n => Y
    let br : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))
        (Rep a.pair.quotient) :=
      StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id (schemeStack a.pair.quotient.left).toSchPseudofunctor)
        (fun _ _ => rfl)
    ∃ ev : StackOver.Hom (a.mixed m) (Rep ((Over.map a.pair.quotient.hom).obj P)),
      IsStableMapMixedEvaluationProduct X T hT ρ n β a a.pair.quotient Y hM hP br yr ev := by
  intro G M m P br
  let B := a.pair.quotient
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let z := stackActionQuotientForget G Z.stack Z.action
  let bM := StackOver.twoFibreProductSnd m a.classifying
  let bZ := StackOver.twoFibreProductSnd z a.classifying
  let ε : Fin n → StackOver.Hom (a.mixed m) (a.mixed z) := fun i =>
    stackActionMixedQuotientMapAlong G M.stack M.action a.classifying Z.stack Z.action
      (stableMapChowEvaluation X T hT n β ρ i)
  -- For each test scheme `V` and `x ∈ (a.mixed m)(V)`, build `V ⟶ P.left` via `Pi.lift` in `Over B.left`.
  have hcomp_B : ∀ (i : Fin n) (V : Scheme.{0}) (x : (a.mixed m).X.toSchPseudofunctor.obj ⟨op V⟩),
      pt (yoneda.obj Y.left) (((ε i).left.vcomp yr.left |>.app ⟨op V⟩).toFunctor.obj x) ≫ Y.hom =
        pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x) := by
    intro i V x
    let u : (a.mixed z).X.toSchPseudofunctor.obj ⟨op V⟩ := ((ε i).left.app ⟨op V⟩).toFunctor.obj x
    have h1 : pt (yoneda.obj Y.left) ((yr.left.app ⟨op V⟩).toFunctor.obj u) ≫ Y.hom =
        pt (yoneda.obj B.left)
          (((yr.left.vcomp (schemeStackMap Y.hom)).app ⟨op V⟩).toFunctor.obj u) := rfl
    have h2 : pt (yoneda.obj B.left)
        (((yr.left.vcomp (schemeStackMap Y.hom)).app ⟨op V⟩).toFunctor.obj u) =
        pt (yoneda.obj B.left) ((bZ.left.app ⟨op V⟩).toFunctor.obj u) := by
      rw [hyr_base]
      rfl
    obtain ⟨eSnd, _⟩ := stackActionMixedQuotientMapAlong_snd G M.stack M.action a.classifying
      Z.stack Z.action (stableMapChowEvaluation X T hT n β ρ i)
    have h3 : pt (yoneda.obj B.left) ((bZ.left.app ⟨op V⟩).toFunctor.obj u) =
        pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x) :=
      hom_eq (yoneda.obj B.left) ((eSnd.app ⟨op V⟩).toNatTrans.app x)
    exact (h1.trans h2).trans h3
  let objFun : ∀ (V : Scheme.{0}), (a.mixed m).X.toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ P.left) :=
    fun V x =>
      let bV : Over B.left := Over.mk (pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x))
      let f : ∀ i : Fin n, bV ⟶ Y := fun i =>
        Over.homMk (pt (yoneda.obj Y.left) (((ε i).left.vcomp yr.left |>.app ⟨op V⟩).toFunctor.obj x))
          (hcomp_B i V x)
      (Pi.lift f : bV ⟶ P).left
  have hobj_base : ∀ (V : Scheme.{0}) (x : (a.mixed m).X.toSchPseudofunctor.obj ⟨op V⟩),
      objFun V x ≫ P.hom = pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x) := by
    intro V x
    let bV : Over B.left := Over.mk (pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x))
    let f : ∀ i : Fin n, bV ⟶ Y := fun i =>
      Over.homMk (pt (yoneda.obj Y.left) (((ε i).left.vcomp yr.left |>.app ⟨op V⟩).toFunctor.obj x))
        (hcomp_B i V x)
    exact (Pi.lift f : bV ⟶ P).w
  have hobj_π : ∀ (i : Fin n) (V : Scheme.{0}) (x : (a.mixed m).X.toSchPseudofunctor.obj ⟨op V⟩),
      objFun V x ≫ (Pi.π (fun _ : Fin n => Y) i).left =
        pt (yoneda.obj Y.left) (((ε i).left.vcomp yr.left |>.app ⟨op V⟩).toFunctor.obj x) := by
    intro i V x
    let bV : Over B.left := Over.mk (pt (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.obj x))
    let f : ∀ i : Fin n, bV ⟶ Y := fun i =>
      Over.homMk (pt (yoneda.obj Y.left) (((ε i).left.vcomp yr.left |>.app ⟨op V⟩).toFunctor.obj x))
        (hcomp_B i V x)
    exact congrArg CommaMorphism.left (limit.lift_π (Fan.mk bV f) ⟨i⟩)
  have hExt : ∀ {V : Scheme.{0}} {f₁ f₂ : V ⟶ P.left},
      f₁ ≫ P.hom = f₂ ≫ P.hom →
      (∀ i : Fin n, f₁ ≫ (Pi.π (fun _ : Fin n => Y) i).left =
        f₂ ≫ (Pi.π (fun _ : Fin n => Y) i).left) →
      f₁ = f₂ := by
    intro V f₁ f₂ hbase hπ
    let bV : Over B.left := Over.mk (f₁ ≫ P.hom)
    let m₁ : bV ⟶ P := Over.homMk f₁ rfl
    let m₂ : bV ⟶ P := Over.homMk f₂ hbase.symm
    have hm : m₁ = m₂ := Limits.Pi.hom_ext _ _ fun i => by ext; exact hπ i
    exact congrArg CommaMorphism.left hm
  let evLeft : StackInGroupoids.Hom (a.mixed m).X (Rep ((Over.map B.hom).obj P)).X :=
    strongTransToSchemeStack objFun
      (fun {V x y} α => hExt
        (by
          rw [hobj_base, hobj_base]
          exact hom_eq (yoneda.obj B.left) ((bM.left.app ⟨op V⟩).toFunctor.map α))
        (fun i => by
          rw [hobj_π, hobj_π]
          exact hom_eq (yoneda.obj Y.left)
            ((((ε i).left.vcomp yr.left).app ⟨op V⟩).toFunctor.map α)))
      (fun {V' V} f x => hExt
        (by
          rw [hobj_base, Category.assoc, hobj_base]
          exact hom_eq (yoneda.obj B.left)
            ((bM.left.naturality f.op.toLoc).hom.toNatTrans.app x))
        (fun i => by
          rw [hobj_π, Category.assoc, hobj_π]
          exact hom_eq (yoneda.obj Y.left)
            ((((ε i).left.vcomp yr.left).naturality f.op.toLoc).hom.toNatTrans.app x)))
  let ev : StackOver.Hom (a.mixed m) (Rep ((Over.map B.hom).obj P)) :=
    StackOver.Hom.mk' evLeft (fun V x => by
      change objFun V x ≫ (P.hom ≫ B.hom) = (a.mixed m).str x
      rw [← Category.assoc, hobj_base]
      exact bM.str_app V x)
  have hMproper : dmFiniteTypeProperStacks.IsProperStack (a.mixed m) := by
    have hXprop : dmFiniteTypeProperStacks.IsProperStack
        (StackOver.ofSlice M.stack.val M.stack.property.1 M.stack.property.2) :=
      (stableMapDMRealization_properties.{0} X n β).2.2.2.2.2
    exact mixed_isProperStack_of_isProperStack M.stack M.action a hM hXprop
  have hevProper : IsProperMorphismDMStacks hM hP ev :=
    properDMStack_hom_isProper hM hP hMproper ev
  refine ⟨ev, fun V => inferInstanceAs (Functor.IsEquivalence (𝟭 _)), hyr_equiv, hyr_base, hevProper, ?_, fun i => ?_⟩
  · apply strongTrans_eq_of_pt
    intro V x
    exact hobj_base V x
  · apply strongTrans_eq_of_pt
    intro V x
    exact hobj_π i V x

end HodgeAtoms

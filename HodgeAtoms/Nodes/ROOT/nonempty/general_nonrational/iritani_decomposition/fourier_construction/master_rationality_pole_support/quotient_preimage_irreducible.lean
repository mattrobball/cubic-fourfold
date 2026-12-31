module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_thickening
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor_flat
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_two_fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.over_tensor_is_pullback
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pure topology: if `f` is an open map, `C` is irreducible and contained in the range of `f`,
and every fibre over `C` is irreducible, then `f ⁻¹' C` is irreducible. -/
theorem isIrreducible_preimage_of_isOpenMap_of_irreducible_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hopen : IsOpenMap f) {C : Set Y}
    (hsurj : C ⊆ Set.range f) (hC : IsIrreducible C)
    (hfib : ∀ y ∈ C, IsIrreducible (f ⁻¹' {y})) :
    IsIrreducible (f ⁻¹' C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hC.nonempty
    obtain ⟨x, rfl⟩ := hsurj hy
    exact ⟨x, hy⟩
  · intro U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁C, hx₁U₁⟩ ⟨x₂, hx₂C, hx₂U₂⟩
    have hV₁ : IsOpen (f '' U₁) := hopen U₁ hU₁
    have hV₂ : IsOpen (f '' U₂) := hopen U₂ hU₂
    have hne₁ : (C ∩ f '' U₁).Nonempty := ⟨f x₁, hx₁C, x₁, hx₁U₁, rfl⟩
    have hne₂ : (C ∩ f '' U₂).Nonempty := ⟨f x₂, hx₂C, x₂, hx₂U₂, rfl⟩
    obtain ⟨y, hyC, ⟨a₁, ha₁U₁, ha₁eq⟩, ⟨a₂, ha₂U₂, ha₂eq⟩⟩ :=
      hC.isPreirreducible (f '' U₁) (f '' U₂) hV₁ hV₂ hne₁ hne₂
    obtain ⟨x, hxy, hxU⟩ := (hfib y hyC).isPreirreducible U₁ U₂ hU₁ hU₂
      ⟨a₁, ha₁eq, ha₁U₁⟩ ⟨a₂, ha₂eq, ha₂U₂⟩
    refine ⟨x, ?_, hxU⟩
    change f x ∈ C
    rw [show f x = y from hxy]
    exact hyC

/-- Continuity of `stackPointsMap` for any morphism of stacks in groupoids. -/
private theorem stackPointsMap_continuous {X Y : StackInGroupoids.{u}}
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
private theorem stackPointsMap_surjective_of_app_isEquiv {X Y : StackInGroupoids.{u}}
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

/-- The unit map `X ⟶ [X/G]` of a smooth affine group scheme quotient of a Deligne–Mumford
stack is continuous, open and surjective on point spaces. -/
theorem stackActionQuotient_unit_points_continuous_open_surjective {S : Scheme.{u}}
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hX : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (stackActionQuotient G X A).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
      (stackActionQuotientForget G X A).left t)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    let Q := stackActionQuotient G X A
    @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k) ∧
      @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k) ∧
      Function.Surjective (stackPointsMap k) := by
  intro Y Q
  obtain ⟨hts, htu⟩ := trivialTorsorMap_isRepresentableWith G t ht
  have hks := isRepresentableWith_fst_of_isTwoCartesian sq hts
  have hku := isRepresentableWith_fst_of_isTwoCartesian sq htu
  obtain ⟨U, pU, hpU, hpUs⟩ := hX.exists_etale_atlas
  have hpU_sm : IsRepresentableWith (HoldsViaSome @Smooth) pU :=
    ⟨hpU.1, hpU.2.1, fun T a => by
      obtain ⟨R, V, hsm⟩ := hpU.2.2 T a
      exact ⟨R, V, inferInstance⟩⟩
  let AY : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, pU, hpU_sm, hpUs⟩
  let AQ : SmoothAtlas Q.X.toSchPseudofunctor :=
    ⟨U, pU.vcomp k, compositionRepresentableEtaleSmooth pU k hpU hks,
      compositionRepresentableSurjective pU k hpU hpUs hku⟩
  obtain ⟨hYc, _, hYs⟩ := points_atlas_and_space_agreement.2 AY
  obtain ⟨_, hQo, hQs⟩ := points_atlas_and_space_agreement.2 AQ
  have hcomp : ∀ s : U, stackPointsMap k (dmFiniteTypeProperStacks.pointOfScheme Y.X U pU s) =
      dmFiniteTypeProperStacks.pointOfScheme Q.X U (pU.vcomp k) s :=
    fun s => stackPointsMap_pointOfScheme pU k s
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q.X) :=
    dmFiniteTypeProperStacks.pointsTopology Q.X
  refine ⟨stackPointsMap_continuous k, ?_, ?_⟩
  · intro W hW
    have himg : stackPointsMap k '' W =
        dmFiniteTypeProperStacks.pointOfScheme Q.X U (pU.vcomp k) ''
          (dmFiniteTypeProperStacks.pointOfScheme Y.X U pU ⁻¹' W) := by
      ext q
      constructor
      · rintro ⟨y, hyW, rfl⟩
        obtain ⟨s, rfl⟩ := hYs y
        exact ⟨s, hyW, (hcomp s).symm⟩
      · rintro ⟨s, hsW, rfl⟩
        exact ⟨dmFiniteTypeProperStacks.pointOfScheme Y.X U pU s, hsW, hcomp s⟩
    rw [himg]
    exact hQo _ (hW.preimage hYc)
  · intro q
    obtain ⟨s, rfl⟩ := hQs q
    exact ⟨dmFiniteTypeProperStacks.pointOfScheme Y.X U pU s, hcomp s⟩

/-- The underlying scheme of a split torus over a field is irreducible. -/
private theorem splitTorus_irreducibleSpace {L : Type u} [Field L] (r : ℕ) :
    IrreducibleSpace (TauCeti.SplitTorus.groupScheme L (ULift.{u} (Fin r))).X.left := by
  let φ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →ₙ* (ULift.{u} (Fin r) → Multiplicative ℤ) :=
    { toFun := fun x i => Multiplicative.ofAdd ((Multiplicative.toAdd x) i)
      map_mul' := fun x y => by funext i; rfl }
  have hφ : Function.Injective φ := fun x y h => by
    apply Multiplicative.toAdd.injective
    ext i
    exact Multiplicative.ofAdd.injective (congrFun h i)
  have : UniqueProds (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    UniqueProds.of_injective_mulHom φ hφ inferInstance
  have : IsDomain (MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := inferInstance
  have : IsDomain (TauCeti.DiagonalizableGroup.coordinateRing L
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj := by
    change IsDomain (MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    infer_instance
  rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_X_left]
  infer_instance

/-- Rewriting the base of a torsor along an equality preserves the underlying scheme and maps. -/
private theorem quotientStackObj_cast_fields {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {B₁ B₂ : Over S} (h : B₂ = B₁) (Q : QuotientStackObj G (Over.mk (𝟙 S)) B₁) :
    let Q' : QuotientStackObj G (Over.mk (𝟙 S)) B₂ := h ▸ Q
    Q'.E.left = Q.E.left ∧
      ∀ (σ : S ⟶ Q.E.left),
        (σ ≫ eqToHom (by subst h; rfl) : S ⟶ Q'.E.left) ≫ Q'.eps.left = σ ≫ Q.eps.left ∧
        (σ ≫ eqToHom (by subst h; rfl) : S ⟶ Q'.E.left) ≫ Q'.π.left =
          σ ≫ Q.π.left ≫ eqToHom (congrArg Comma.left h.symm) := by
  subst h
  intro Q'
  dsimp only [Q']
  refine ⟨rfl, fun σ => ?_⟩
  simp

/-- The trivial-torsor map `t : S ⟶ BG` is isomorphic to the atlas map `πP` of `quotientPointRep`. -/
private theorem quotientPointRep_iso_trivialTorsor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (πP : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hrep : ∀ (T : Scheme.{u})
      (t' : (schemeStack T).toSchPseudofunctor.StrongTrans
        (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor),
      let a_T := (t'.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      let g_T := SliceExtension.g a_T
      let Q_T : QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk g_T) :=
        (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
      ∃ R : SpaceRep πP t',
        ∃ e : R.space ≅ yoneda.obj Q_T.E.left,
          e.inv ≫ R.toSource = yoneda.map Q_T.eps.left ∧
          e.inv ≫ R.toBase = yoneda.map Q_T.π.left)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory πP t) := by
  let c : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨R₀, e₀, hsrc, hbase⟩ := hrep S c
  obtain ⟨σ, hσπ, hσε⟩ := quotientAtlasMap_section G.X (Over.mk (𝟙 S))
  let a_S := (c.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))
  let hcf := quotientStackObj_cast_fields (SliceExtension.base_eq a_S).symm
    (a_S.1.fiber : QuotientStackObj G.X (Over.mk (𝟙 S)) a_S.1.base)
  let s : S ⟶ (((SliceExtension.base_eq a_S).symm ▸ a_S.1.fiber :
      QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk (SliceExtension.g a_S))).E.left) :=
    σ ≫ eqToHom hcf.1.symm
  have hsε : s ≫ (((SliceExtension.base_eq a_S).symm ▸ a_S.1.fiber :
      QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk (SliceExtension.g a_S))).eps.left) = 𝟙 S :=
    (hcf.2 σ).1.trans hσε
  have hsπ : s ≫ (((SliceExtension.base_eq a_S).symm ▸ a_S.1.fiber :
      QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk (SliceExtension.g a_S))).π.left) = 𝟙 S := by
    refine (hcf.2 σ).2.trans ?_
    exact hσπ
  have hz₁ : R₀.toSource.app (op S) (e₀.inv.app (op S) s) = 𝟙 S := by
    have h := congrArg (fun φ => φ.app (op S) s) hsrc
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans hsε
  have hz₂ : R₀.toBase.app (op S) (e₀.inv.app (op S) s) = 𝟙 S := by
    have h := congrArg (fun φ => φ.app (op S) s) hbase
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans hsπ
  obtain ⟨i₁⟩ := nonempty_iso_of_spaceRep_point πP c R₀ (e₀.inv.app (op S) s) hz₁ hz₂
  obtain ⟨P, sP, hsP, -, hc⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G P c ⟨eqToIso hc⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨sP.left⟩⟩
  have h₁ : sP.left ≫ P.π.left = 𝟙 S := congrArg CommaMorphism.left hsP
  have h₂ : sP.left ≫ P.E.hom = 𝟙 S := (Over.w sP).trans (Category.id_comp _)
  have key : ∀ (a b : S ⟶ S), a = 𝟙 S → b = 𝟙 S →
      ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨b⟩⟩) →
      Nonempty ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := key _ _ h₁ h₂ m
  let i₂ := (StackInGroupoids.yonedaEquiv S
    (quotientStackOver G.X (Over.mk (𝟙 S))).X).functor.preimageIso j
  exact ⟨i₁ ≪≫ i₂⟩

/-- The total space of the trivial torsor over `U` is isomorphic as a scheme to `(G.X ⊗ U).left`. -/
private theorem trivialTorsorFunctor_totalSpace_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (U : Over S) :
    Nonempty (((trivialTorsorFunctor G).obj U).fiber.E.left ≅ (G.X ⊗ U).left) := by
  let R : QuotientStackObj G.X (Over.mk (𝟙 S)) U :=
    { E := G.X ⊗ U
      π := snd G.X U
      act := TauCeti.freeModObj G.X U
      isTorsor := trivialTorsor_isFppfGTorsor_of_flat G.X U
      eps := Over.homMk ((snd G.X U).left ≫ U.hom) ((Category.comp_id _).trans (Over.w _))
      isEquivariant := by
        let _ : ModObj G.X (G.X ⊗ U) := TauCeti.freeModObj G.X U
        exact ⟨Over.mkIdTerminal.hom_ext _ _⟩ }
  let sec : U ⟶ R.E := CartesianMonoidalCategory.lift (toUnit U ≫ η[G.X]) (𝟙 U)
  have hsec : sec ≫ R.π = 𝟙 U := CartesianMonoidalCategory.lift_snd _ _
  obtain ⟨e, -, -⟩ := trivialTorsorFunctor_iso_of_section G R sec hsec
  exact ⟨(Over.forget S).mapIso ((Mod.forget G.X).mapIso ((torsorTotalSpace G).mapIso e))⟩

/-- Every fibre of the unit map `X ⟶ [X/T]` for a split torus `T` over a field `K` acting on
a Deligne–Mumford stack `X` is irreducible. -/
theorem stackActionQuotient_splitTorus_unit_fiber_isIrreducible
    (K : Type u) [Field K] (r : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r)))) X.val)
    (hX : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K)))
      (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X)
    (sq : IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
      (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).left t)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ Spec (CommRingCat.of K)),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice
              (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
              (Over.mk (𝟙 (Spec (CommRingCat.of K)))))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
          (trivialTorsorFunctor (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r)))).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
            (Over.mk (𝟙 (Spec (CommRingCat.of K)))))).map e.hom = eqToHom h)
    (q : dmFiniteTypeProperStacks.points
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).X) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology Y.X) (stackPointsMap k ⁻¹' {q}) := by
  intro Y
  let S := Spec (CommRingCat.of K)
  let σ := ULift.{u} (Fin r)
  let G := TauCeti.SplitTorus.groupScheme K σ
  let Q := stackActionQuotient G X A
  let qf : StackInGroupoids.Hom Q.X (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    (stackActionQuotientForget G X A).left
  have : IsAffineHom G.X.hom := splitTorus_isAffineHom r
  have : Flat G.X.hom := splitTorus_flat r
  have : LocallyOfFinitePresentation G.X.hom := splitTorus_locallyOfFinitePresentation r
  have : Smooth G.X.hom := splitTorus_smooth r
  have : QuasiCompact G.X.hom := inferInstance
  obtain ⟨_, _, hsurj⟩ := stackActionQuotient_unit_points_continuous_open_surjective G X A hX k t sq ht
  obtain ⟨y₀, hy₀⟩ := hsurj q
  obtain ⟨⟨F0, hF0, x₀⟩, hx₀⟩ := StackPoints.exists_rep (show StackPoints Y.X from y₀)
  obtain ⟨L, hL, ⟨eL⟩⟩ := hF0
  let _ : Field L := hL.toField
  let SL := Spec L
  have hSL : IsSpecOfField SL := ⟨L, hL, ⟨Iso.refl SL⟩⟩
  let xL : Y.X.toSchPseudofunctor.obj ⟨op SL⟩ :=
    (Y.X.toSchPseudofunctor.map eL.inv.op.toLoc).toFunctor.obj x₀
  let yL : StackInGroupoids.Hom (schemeStack SL) Y.X :=
    (StackInGroupoids.yonedaEquiv SL Y.X).inverse.obj xL
  let s0 : dmFiniteTypeProperStacks.points (schemeStack SL) :=
    StackPoints.mk ⟨SL, hSL, (show ULift.{u + 1} (Discrete (SL ⟶ SL)) from ⟨⟨𝟙 SL⟩⟩)⟩
  have hSL_sub : Subsingleton (dmFiniteTypeProperStacks.points (schemeStack SL)) := by
    have hH := isHomeomorph_stackPointsOfScheme_id SL
    have : Subsingleton SL := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    refine ⟨fun a b => ?_⟩
    obtain ⟨p1, rfl⟩ := hH.surjective a
    obtain ⟨p2, rfl⟩ := hH.surjective b
    exact congrArg _ (Subsingleton.elim p1 p2)
  have hyL_pt : ∀ s : dmFiniteTypeProperStacks.points (schemeStack SL), stackPointsMap yL s = y₀ := by
    intro s
    rw [Subsingleton.elim s s0]
    have h1 : stackPointsMap yL s0 =
        StackPoints.mk ⟨SL, hSL,
          (yL.app ⟨op SL⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (SL ⟶ SL)) from ⟨⟨𝟙 SL⟩⟩)⟩ := by
      change stackPointsMap yL (StackPoints.mk ⟨SL, hSL, _⟩) = _
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact stackPointsMap_mk yL SL hSL _
    rw [h1, ← hx₀]
    have he1 : (yL.app ⟨op SL⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (SL ⟶ SL)) from ⟨⟨𝟙 SL⟩⟩) ≅ xL :=
      (StackInGroupoids.yonedaEquiv SL Y.X).counitIso.app xL
    exact StackPoints.mk_eq_of_pullback_iso hSL ⟨L, hL, ⟨eL⟩⟩ hSL (𝟙 SL) eL.inv
      ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId ⟨op SL⟩)).app _ ≪≫ he1)
  -- Base map `u : SL ⟶ S` induced by `yL.vcomp Y.toBase`.
  let u : SL ⟶ S :=
    (((yL.vcomp Y.toBase).app ⟨op SL⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (SL ⟶ SL)) from ⟨⟨𝟙 SL⟩⟩)).down.as
  have hu_iso : @Iso ((schemeStack SL).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (yL.vcomp Y.toBase) (HodgeAtoms.schemeStackMap u) := by
    refine (StackInGroupoids.yonedaEquiv SL (schemeStack S)).fullyFaithfulFunctor.preimageIso ?_
    change ((yL.vcomp Y.toBase).app ⟨op SL⟩).toFunctor.obj ⟨⟨𝟙 SL⟩⟩ ≅
      ((HodgeAtoms.schemeStackMap u).app ⟨op SL⟩).toFunctor.obj ⟨⟨𝟙 SL⟩⟩
    refine eqToIso ?_
    have hsc := HodgeAtoms.Stack.schemeStackMap_app_obj_point u (b := op SL) (𝟙 SL)
    rw [Category.id_comp] at hsc
    exact hsc.symm
  -- Pasted 2-Cartesian square for `P = twoFibreProductStack k (yL.vcomp k)`.
  let P := twoFibreProductStack k (yL.vcomp k)
  let fstP : StackInGroupoids.Hom P Y.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} k (yL.vcomp k)
  let sndP : StackInGroupoids.Hom P (schemeStack SL) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} k (yL.vcomp k)
  -- `Set.range (stackPointsMap fstP) = stackPointsMap k ⁻¹' {q}`.
  have hrange : Set.range (stackPointsMap fstP) = stackPointsMap k ⁻¹' {q} := by
    ext y
    constructor
    · rintro ⟨r0, rfl⟩
      have hsq1 : stackPointsMap k (stackPointsMap fstP r0) = stackPointsMap (fstP.vcomp k) r0 :=
        congrFun (stackPointsMap_comp_of_iso fstP k (fstP.vcomp k) (Iso.refl _)) r0
      have hsq2 : stackPointsMap (yL.vcomp k) (stackPointsMap sndP r0) =
          stackPointsMap (fstP.vcomp k) r0 :=
        congrFun (stackPointsMap_comp_of_iso sndP (yL.vcomp k) (fstP.vcomp k)
          (TauCeti.Stack.twoFiberProduct.iso k (yL.vcomp k)).symm) r0
      have hsq3 : stackPointsMap k (stackPointsMap yL (stackPointsMap sndP r0)) =
          stackPointsMap (yL.vcomp k) (stackPointsMap sndP r0) :=
        congrFun (stackPointsMap_comp_of_iso yL k (yL.vcomp k) (Iso.refl _)) (stackPointsMap sndP r0)
      change stackPointsMap k (stackPointsMap fstP r0) = q
      rw [hsq1, ← hsq2, ← hsq3, hyL_pt (stackPointsMap sndP r0), hy₀]
    · intro hy
      change stackPointsMap k y = q at hy
      have hmatch : stackPointsMap k y = stackPointsMap (yL.vcomp k) s0 := by
        have hsq3 : stackPointsMap k (stackPointsMap yL s0) = stackPointsMap (yL.vcomp k) s0 :=
          congrFun (stackPointsMap_comp_of_iso yL k (yL.vcomp k) (Iso.refl _)) s0
        rw [← hsq3, hyL_pt s0, hy₀, hy]
      obtain ⟨r0, hr1, -⟩ := exists_twoFiberProduct_point k (yL.vcomp k) y s0 hmatch
      exact ⟨r0, hr1⟩
  -- Build a 2-Cartesian square with apex `P` over `t` and `(schemeStackMap u).vcomp t`.
  have sqP0 : IsTwoCartesian (fstP.vcomp Y.toBase) sndP t ((yL.vcomp k).vcomp qf) :=
    isTwoCartesian_paste_left (A' := P) (isTwoCartesian_swap sq)
      (stackTwoFibreProductCartesianCell_isTwoCartesian k (yL.vcomp k)) rfl rfl
  obtain ⟨cellSq⟩ := sq.twoCell
  have hbotIso : @Iso ((schemeStack SL).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((yL.vcomp k).vcomp qf) ((HodgeAtoms.schemeStackMap u).vcomp t) := by
    let yL' : (schemeStack SL).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := yL
    let k' : Y.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := k
    let qf' : Q.X.toSchPseudofunctor ⟶ (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor := qf
    let tb' : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := Y.toBase
    let t' : (schemeStack S).toSchPseudofunctor ⟶ (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor := t
    exact (Bicategory.associator (B := SchPseudofunctor.{u}) yL' k' qf') ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) yL' cellSq) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) yL' tb' t').symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hu_iso t')
  have sqP : IsTwoCartesian (fstP.vcomp Y.toBase) sndP t ((HodgeAtoms.schemeStackMap u).vcomp t) :=
    isTwoCartesian_of_iso_top_bot (Iso.refl _) hbotIso sqP0
  -- Compare `t` with `πP` from `quotientPointRep` and obtain a scheme equivalence for `P`.
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G.X (Over.mk (𝟙 S))
  obtain ⟨hπP_iso_t⟩ := quotientPointRep_iso_trivialTorsor G πP hrep t ht
  obtain ⟨RL, eLrep, -, -⟩ := hrep SL ((HodgeAtoms.schemeStackMap u).vcomp t)
  have sqL_π := spaceRep_isTwoCartesian πP ((HodgeAtoms.schemeStackMap u).vcomp t) RL eLrep.symm
  have sqL : IsTwoCartesian _ _ t ((HodgeAtoms.schemeStackMap u).vcomp t) :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot (Iso.refl _) hπP_iso_t (isTwoCartesian_swap sqL_π))
  obtain ⟨eEq, heEq, -, -⟩ := exists_apex_equivalence_both_edges sqL sqP
  -- Identify the representing scheme `Q_L.E.left` with `(SplitTorus.groupScheme L σ).X.left`.
  let a_L := (((HodgeAtoms.schemeStackMap u).vcomp t).app ⟨op SL⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (SL ⟶ SL)) from ⟨⟨𝟙 SL⟩⟩)
  let g_L := SliceExtension.g a_L
  let Q_L : QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk g_L) :=
    (SliceExtension.base_eq a_L).symm ▸ a_L.1.fiber
  have haL_eq : a_L = (t.app ⟨op SL⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (SL ⟶ S)) from ⟨⟨u⟩⟩) := by
    have hsc := HodgeAtoms.Stack.schemeStackMap_app_obj_point u (b := op SL) (𝟙 SL)
    rw [Category.id_comp] at hsc
    exact congrArg (t.app ⟨op SL⟩).toFunctor.obj hsc
  obtain ⟨eT, -, -⟩ := ht SL u
  let eScheme1 : Q_L.E.left ≅ ((trivialTorsorFunctor G).obj (Over.mk u)).fiber.E.left := by
    have hcast : Q_L.E.left = (a_L.1.fiber : QuotientStackObj G.X (Over.mk (𝟙 S)) a_L.1.base).E.left :=
      (quotientStackObj_cast_fields (SliceExtension.base_eq a_L).symm
        (a_L.1.fiber : QuotientStackObj G.X (Over.mk (𝟙 S)) a_L.1.base)).1
    let htot := (Over.forget S).mapIso ((Mod.forget G.X).mapIso ((torsorTotalSpace G).mapIso eT))
    exact eqToIso hcast ≪≫ eqToIso (by rw [haL_eq]; rfl) ≪≫ htot
  obtain ⟨eTriv⟩ := trivialTorsorFunctor_totalSpace_iso G (Over.mk u)
  let ePb : (G.X ⊗ Over.mk u).left ≅ pullback G.X.hom u :=
    (HodgeAtoms.isPullback_overTensor G.X (Over.mk u)).isoPullback
  let ePull : pullback G.X.hom u ≅ ((Over.pullback u).mapGrp.obj G).X.left := Iso.refl _
  let eTorus : ((Over.pullback u).mapGrp.obj G).X.left ≅
      (TauCeti.SplitTorus.groupScheme L σ).X.left :=
    (Over.forget SL).mapIso ((Grp.forget (Over SL)).mapIso
      (((Over.pullback u).mapGrp.mapIso (splitTorusOverSpecIso K σ).symm) ≪≫
        splitTorusBaseChangeIso u σ))
  let eQL : Q_L.E.left ≅ (TauCeti.SplitTorus.groupScheme L σ).X.left :=
    eScheme1 ≪≫ eTriv ≪≫ ePb ≪≫ ePull ≪≫ eTorus
  have : IrreducibleSpace (TauCeti.SplitTorus.groupScheme L σ).X.left :=
    splitTorus_irreducibleSpace r
  have : IrreducibleSpace Q_L.E.left :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eQL)).irreducibleSpace_iff.mpr inferInstance
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points P) :=
    dmFiniteTypeProperStacks.pointsTopology P
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Q_L.E.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack Q_L.E.left)
  have hP_irr : IrreducibleSpace (dmFiniteTypeProperStacks.points P) := by
    have hH := isHomeomorph_stackPointsOfScheme_id Q_L.E.left
    have hsurjE := stackPointsMap_surjective_of_app_isEquiv eEq heEq
    have hcontE := stackPointsMap_continuous eEq
    have htop : dmFiniteTypeProperStacks.pointsTopology (schemeStack Q_L.E.left) =
        StackPoints.instTopologicalSpace (schemeStack Q_L.E.left) :=
      dmFiniteTypeProperStacks_pointsTopology (schemeStack Q_L.E.left)
    have hSchUniv : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points (schemeStack Q_L.E.left))) := by
      have hHsurj : Function.Surjective (show Q_L.E.left →
          dmFiniteTypeProperStacks.points (schemeStack Q_L.E.left) from
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack Q_L.E.left).toSchPseudofunctor)) :=
        hH.surjective
      rw [← Set.range_eq_univ.mpr hHsurj, ← Set.image_univ]
      have hHcont : @Continuous _ _ inferInstance
          (dmFiniteTypeProperStacks.pointsTopology (schemeStack Q_L.E.left))
          (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack Q_L.E.left).toSchPseudofunctor)) := by
        rw [htop]; exact hH.continuous
      exact (IrreducibleSpace.isIrreducible_univ (X := Q_L.E.left)).image _ hHcont.continuousOn
    have hPUniv : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points P)) := by
      rw [← Set.range_eq_univ.mpr hsurjE, ← Set.image_univ]
      exact hSchUniv.image _ hcontE.continuousOn
    obtain ⟨p0, _⟩ := hPUniv.1
    exact { isPreirreducible_univ := hPUniv.2, toNonempty := ⟨p0⟩ }
  rw [← hrange, ← Set.image_univ]
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  exact (IrreducibleSpace.isIrreducible_univ (X := dmFiniteTypeProperStacks.points P)).image
    (stackPointsMap fstP) (stackPointsMap_continuous fstP).continuousOn

/-- Pulling back a closed irreducible subset of the point space of a split-torus quotient
`[X/T]` along the unit map `X ⟶ [X/T]` gives an integral closed substack of `X`. -/
theorem exists_integralClosedSubstack_of_quotient_irreducible
    (K : Type u) [Field K] (r : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r)))) X.val)
    (hY : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofSlice X.val X.property.1 X.property.2) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofSlice X.val X.property.1 X.property.2))
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K)))
      (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X)
    (sq : IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
      (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).left t)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ Spec (CommRingCat.of K)),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice
              (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
              (Over.mk (𝟙 (Spec (CommRingCat.of K)))))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
          (trivialTorsorFunctor (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r)))).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
            (Over.mk (𝟙 (Spec (CommRingCat.of K)))))).map e.hom = eqToHom h)
    (C : Set (dmFiniteTypeProperStacks.points
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))) X A).X))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology _) C)
    (hCirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology _) C) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    ∃ V : IntegralClosedSubstack Y, ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C := by
  intro Y
  let G := TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))
  have : IsAffineHom G.X.hom := splitTorus_isAffineHom r
  have : Flat G.X.hom := splitTorus_flat r
  have : LocallyOfFinitePresentation G.X.hom := splitTorus_locallyOfFinitePresentation r
  have : Smooth G.X.hom := splitTorus_smooth r
  have : QuasiCompact G.X.hom := inferInstance
  obtain ⟨hcont, hopen, hsurj⟩ :=
    stackActionQuotient_unit_points_continuous_open_surjective G X A hY.1 k t sq ht
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (stackActionQuotient G X A).X) :=
    dmFiniteTypeProperStacks.pointsTopology (stackActionQuotient G X A).X
  have hclosed : IsClosed (stackPointsMap k ⁻¹' C) := hC.preimage hcont
  have hirr : IsIrreducible (stackPointsMap k ⁻¹' C) :=
    isIrreducible_preimage_of_isOpenMap_of_irreducible_fibers hopen
      (fun y _ => hsurj y) hCirr
      (fun q _ => stackActionQuotient_splitTorus_unit_fiber_isIrreducible K r X A hY.1 k t sq ht q)
  exact exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY
    (stackPointsMap k ⁻¹' C) hclosed hirr

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_chart_generic_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.krull_dim_eq_height_of_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Dimension formula for one flat inverse-image component at generic points:
if `ηZ` is a generic point of the component `Z` and `ηV` is a generic point
of `V` lying under it along the flat morphism `f`, then the dimension of `Z`
is the dimension of `V` plus the Krull dimension of the fibre of the point
space of `Z` over `ηV`. -/
@[blueprint "flat_component_dimension_add_fibre"]
theorem flatComponent_dimension_eq_add_fibre {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z)
    (ηZ : dmFiniteTypeProperStacks.points Z.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points V.W.toStack)
    (hηZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      ηZ Set.univ)
    (hηV : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      ηV Set.univ)
    (hmap : stackPointsMap f.left (Z.W.pointsMap ηZ) = V.W.pointsMap ηV) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    Z.dimension = V.dimension + topologicalKrullDim
      {η : dmFiniteTypeProperStacks.points Z.W.toStack //
        stackPointsMap f.left (Z.W.pointsMap η) = V.W.pointsMap ηV} := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hZprops := closedSubstack_inherits_stack_properties X Z
  have hVprops := closedSubstack_inherits_stack_properties Y V
  -- An affine étale chart of `V` over `Spec K`.
  obtain ⟨U_Vover, p_Vover, -, hsV, hpV, hpVsurj⟩ :=
    exists_affine_etale_atlas (V.W.toStackOver Y)
      (closedSubstack_is_delignemumford Y V) (closedSubstack_is_finite_type Y V)
  let U_V : Scheme.{u} := U_Vover.left
  let sV : U_V ⟶ Spec (CommRingCat.of K) := U_Vover.hom
  let p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack := p_Vover.left
  -- The induced map `Z → V` and its lift.
  let φ : StackInGroupoids.Hom Z.W.toStack Y.X := (Z.W.inclusionOver X).left.vcomp f.left
  have hφmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T ((φ.app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hZ.1 T w.obj w.property
  let rlift := Z.W.liftOver V.W f hφmem
  let liftHom : StackInGroupoids.Hom Z.W.toStack V.W.toStack := rlift.left
  have hfac : rlift.left.vcomp (V.W.inclusionOver Y).left = φ :=
    V.W.lift_comp_inclusion φ hφmem
  have hfac' : liftHom.vcomp (V.W.inclusionOver Y).left = φ := hfac
  -- An étale atlas of `Z ×_V U_V` with its projection `g : U_Z ⟶ U_V`.
  obtain ⟨U_Z, p_Z, hpZ, hUnoeth, sZ, hsZ, r, g, hr, hrSurj, ⟨eZ, eV, heq⟩, hgLFT, hgLFP⟩ :=
    flat_inverse_image_fibre_chart_atlas K f V Z hZ U_V p_V sV hpV hsV
  -- Points of the fibre product: a point of `Z` and a point of `U_V` over its image in `V`
  -- are paired by a point of `U_Z`.
  have pair_point : ∀ (η : dmFiniteTypeProperStacks.points Z.W.toStack) (y : U_V),
      StackPoints.ofScheme p_V y = stackPointsMap liftHom η →
      ∃ s : U_Z, StackPoints.ofScheme p_Z s = η ∧
        StackPoints.ofScheme p_V (g s) = stackPointsMap liftHom η := by
    intro η y hy
    obtain ⟨⟨L1, hL1, a⟩, haη⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from η)
    let b : V.W.toStack.toSchPseudofunctor.obj (.mk (op L1)) :=
      (liftHom.app ⟨op L1⟩).toFunctor.obj a
    have hv1 : (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) =
        stackPointsMap liftHom η :=
      (stackPointsMap_mk liftHom L1 hL1 a).symm.trans (congrArg (stackPointsMap liftHom) haη)
    let cU : V.W.toStack.toSchPseudofunctor.obj (.mk (op U_V)) :=
      (p_V.app (.mk (op U_V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U_V ⟶ U_V)) from ⟨⟨𝟙 U_V⟩⟩)
    let cy : V.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec (U_V.residueField y)))) :=
      (V.W.toStack.toSchPseudofunctor.map (U_V.fromSpecResidueField y).op.toLoc).toFunctor.obj cU
    have hcy_eq : (Quot.mk _ ⟨Spec (U_V.residueField y),
          ⟨U_V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, cy⟩ :
          StackPoints V.W.toStack) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk]
    have hcy : (Quot.mk _ ⟨Spec (U_V.residueField y),
          ⟨U_V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, cy⟩ :
          StackPoints V.W.toStack) =
        StackPoints.ofScheme p_V y :=
      hcy_eq.trans (dmFiniteTypeProperStacks_pointOfScheme p_V y)
    have hveq : (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) =
        Quot.mk _ ⟨Spec (U_V.residueField y),
          ⟨U_V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, cy⟩ :=
      hv1.trans (hy.symm.trans hcy.symm)
    obtain ⟨L, hL, i, j, ⟨eV'⟩⟩ := stackPoints_exact.mp hveq
    let aL : Z.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (Z.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a
    let bL : V.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (V.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj b
    let cyL : V.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (V.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj cy
    let dU : (schemeStack U_V).toSchPseudofunctor.obj (.mk (op L)) :=
      show ULift.{u + 1} (Discrete (L ⟶ U_V)) from ⟨⟨j ≫ U_V.fromSpecResidueField y⟩⟩
    have haL : (liftHom.app (.mk (op L))).toFunctor.obj aL ≅ bL :=
      (Cat.Hom.toNatIso (liftHom.naturality i.op.toLoc)).app a
    have hdU : (p_V.app (.mk (op L))).toFunctor.obj dU ≅ cyL := by
      have hnat := (Cat.Hom.toNatIso
        (p_V.naturality (j ≫ U_V.fromSpecResidueField y).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U_V ⟶ U_V)) from ⟨⟨𝟙 U_V⟩⟩)
      have hcomp := (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapComp
        (U_V.fromSpecResidueField y).op.toLoc j.op.toLoc)).app cU
      exact hnat ≪≫ hcomp
    let eP : (liftHom.app (.mk (op L))).toFunctor.obj aL ≅
        (p_V.app (.mk (op L))).toFunctor.obj dU :=
      haL ≪≫ eV' ≪≫ hdU.symm
    let wP : (twoFibreProductStack liftHom p_V).toSchPseudofunctor.obj (.mk (op L)) :=
      ⟨aL, dU, eP⟩
    let ξP : StackPoints (twoFibreProductStack liftHom p_V) := Quot.mk _ ⟨L, hL, wP⟩
    let fstP : StackInGroupoids.Hom (twoFibreProductStack liftHom p_V) Z.W.toStack :=
      TauCeti.Stack.twoFiberProduct.fst liftHom p_V
    let sndP : StackInGroupoids.Hom (twoFibreProductStack liftHom p_V) (schemeStack U_V) :=
      TauCeti.Stack.twoFiberProduct.snd liftHom p_V
    have hrSmooth : IsRepresentableWith (HoldsViaSome @Smooth) r :=
      ⟨hr.1, hr.2.1, fun S s => by
        obtain ⟨R, π, hπ⟩ := hr.2.2 S s
        exact ⟨R, π, by have := hπ; infer_instance⟩⟩
    let Aatlas : SmoothAtlas (twoFibreProductStack liftHom p_V).toSchPseudofunctor :=
      ⟨U_Z, r, hrSmooth, hrSurj⟩
    obtain ⟨s, hs⟩ := smoothAtlas_pointOfScheme_surjective _ Aatlas ξP
    have hs' : StackPoints.ofScheme r s = ξP := by
      rw [← dmFiniteTypeProperStacks_pointOfScheme]
      exact hs
    have hfstξ : stackPointsMap fstP ξP =
        (Quot.mk _ ⟨L, hL, aL⟩ : StackPoints Z.W.toStack) :=
      stackPointsMap_mk fstP L hL wP
    have haLeq : (Quot.mk _ ⟨L, hL, aL⟩ : StackPoints Z.W.toStack) =
        Quot.mk _ ⟨L1, hL1, a⟩ := by
      refine stackPoints_exact.mpr ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        (Z.W.toStack.toSchPseudofunctor.mapId (.mk (op L)))).app aL
    have hsndξ : stackPointsMap sndP ξP =
        (Quot.mk _ ⟨L, hL, dU⟩ : StackPoints (schemeStack U_V)) :=
      stackPointsMap_mk sndP L hL wP
    have hpVξ : stackPointsMap p_V (Quot.mk _ ⟨L, hL, dU⟩ : StackPoints (schemeStack U_V)) =
        (Quot.mk _ ⟨L, hL, (p_V.app (.mk (op L))).toFunctor.obj dU⟩ :
          StackPoints V.W.toStack) :=
      stackPointsMap_mk p_V L hL dU
    have hpVdUeq : (Quot.mk _ ⟨L, hL, (p_V.app (.mk (op L))).toFunctor.obj dU⟩ :
          StackPoints V.W.toStack) =
        Quot.mk _ ⟨L1, hL1, b⟩ := by
      refine stackPoints_exact.mpr ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          (V.W.toStack.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫ hdU ≪≫ eV'.symm
    have hmodZ : Pseudofunctor.StrongTrans.Modification
        (r ≫ TauCeti.Stack.twoFiberProduct.fst liftHom p_V) p_Z := eZ.hom.as
    have hmodV : Pseudofunctor.StrongTrans.Modification
        (r ≫ TauCeti.Stack.twoFiberProduct.snd liftHom p_V) (schemeStackMap g) :=
      eV.hom.as
    refine ⟨s, ?_, ?_⟩
    · have eZ1 : StackPoints.ofScheme p_Z s = StackPoints.ofScheme (r.vcomp fstP) s :=
        (StackPoints.ofScheme_eq_of_modification hmodZ s).symm
      have eZ2 : StackPoints.ofScheme (r.vcomp fstP) s =
          stackPointsMap fstP (StackPoints.ofScheme r s) :=
        (stackPointsMap_ofScheme_comp r fstP s).symm
      have eZ3 : stackPointsMap fstP (StackPoints.ofScheme r s) =
          (Quot.mk _ ⟨L1, hL1, a⟩ : StackPoints Z.W.toStack) :=
        (congrArg (stackPointsMap fstP) hs').trans (hfstξ.trans haLeq)
      exact eZ1.trans (eZ2.trans (eZ3.trans haη))
    · have eV1 : StackPoints.ofScheme p_V (g s) =
          StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) s :=
        (StackPoints.ofScheme_precomp p_V g s).symm
      have eV2 : StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) s =
          stackPointsMap p_V (StackPoints.ofScheme (schemeStackMap g) s) :=
        (stackPointsMap_ofScheme_comp (schemeStackMap g) p_V s).symm
      have eV3 : StackPoints.ofScheme (schemeStackMap g) s =
          stackPointsMap sndP (StackPoints.ofScheme r s) := by
        rw [← StackPoints.ofScheme_eq_of_modification hmodV s]
        exact (stackPointsMap_ofScheme_comp r sndP s).symm
      have eV4 : StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) s =
          (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) :=
        eV2.trans ((congrArg (stackPointsMap p_V) eV3).trans
          ((congrArg (stackPointsMap p_V) (congrArg (stackPointsMap sndP) hs')).trans
            ((congrArg (stackPointsMap p_V) hsndξ).trans (hpVξ.trans hpVdUeq))))
      exact eV1.trans (eV4.trans hv1)
  -- Closed-substack points maps are the inclusion point maps.
  have hιVeq : ∀ θ : dmFiniteTypeProperStacks.points V.W.toStack,
      V.W.pointsMap θ = stackPointsMap (V.W.inclusionOver Y).left θ :=
    fun θ => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver Y V.W) θ).symm
  have hιZeq : ∀ θ : dmFiniteTypeProperStacks.points Z.W.toStack,
      Z.W.pointsMap θ = stackPointsMap (Z.W.inclusionOver X).left θ :=
    fun θ => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X Z.W) θ).symm
  have hcomp1 : ∀ θ : dmFiniteTypeProperStacks.points Z.W.toStack,
      stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap liftHom θ) =
        stackPointsMap φ θ :=
    fun θ => (congrFun (stackPointsMap_comp_of_iso liftHom _
      (liftHom.vcomp (V.W.inclusionOver Y).left) (Iso.refl _)) θ).trans
      (congrArg (fun ψ => stackPointsMap ψ θ) hfac')
  have hcomp2 : ∀ θ : dmFiniteTypeProperStacks.points Z.W.toStack,
      stackPointsMap f.left (stackPointsMap (Z.W.inclusionOver X).left θ) =
        stackPointsMap φ θ :=
    fun θ => congrFun (stackPointsMap_comp_of_iso _ f.left φ (Iso.refl _)) θ
  have hliftηZ : stackPointsMap liftHom ηZ = ηV := by
    apply V.W.pointsMap_embedding.injective
    exact ((hιVeq _).trans (hcomp1 ηZ)).trans
      (((hcomp2 ηZ).symm.trans (congrArg (stackPointsMap f.left) (hιZeq ηZ).symm)).trans hmap)
  -- A point of `U_V` over `ηV`, paired with `ηZ`.
  have hpVsm : IsRepresentableWith (HoldsViaSome @Smooth) p_V := by
    refine ⟨hpV.1, hpV.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpV.2.2 T t
    have hEt : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hEt⟩
  let AV : SmoothAtlas V.W.toStack.toSchPseudofunctor := ⟨U_V, p_V, hpVsm, hpVsurj⟩
  obtain ⟨y0, hy0⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack AV
    (show StackPoints V.W.toStack from ηV)
  have hy0' : StackPoints.ofScheme p_V y0 = stackPointsMap liftHom ηZ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hy0.trans hliftηZ.symm
  obtain ⟨x, hxZ, hxV⟩ := pair_point ηZ y0 hy0'
  -- Heights of `x` and `g x` are the dimensions of `Z` and `V`.
  have hxdim : (Order.height x : WithBot ℕ∞) = Z.dimension :=
    etaleChart_generic_height K Z U_Z p_Z sZ hpZ hsZ x (by rw [hxZ]; exact hηZ)
  have hydim : (Order.height (g x) : WithBot ℕ∞) = V.dimension :=
    etaleChart_generic_height K V U_V p_V sV hpV hsV (g x)
      (by rw [hxV, hliftηZ]; exact hηV)
  letI : U_Z.Over (Spec (CommRingCat.of K)) := ⟨sZ⟩
  letI : U_V.Over (Spec (CommRingCat.of K)) := ⟨sV⟩
  haveI : LocallyOfFiniteType (U_Z ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType sZ)
  haveI : LocallyOfFiniteType (U_V ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType sV)
  haveI : g.IsOver (Spec (CommRingCat.of K)) := ⟨heq⟩
  have hformula := TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber K g x
  -- Continuity of maps on stack point spaces.
  have hcont_spm : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap φ) := by
    intro A B φ
    obtain ⟨f, hfcont, hfmk⟩ := stackPoints_map_continuous φ
    have hfeq : f = stackPointsMap φ := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, w⟩ := a
        rw [hfmk ⟨S, hS, w⟩]
        exact (stackPointsMap_mk φ S hS w).symm
    rw [← hfeq]; exact hfcont
  -- The lift `Z → V` sends the fibre condition to `ηV`, for every point of the fibre.
  have hlift_eq : ∀ η : dmFiniteTypeProperStacks.points Z.W.toStack,
      stackPointsMap f.left (Z.W.pointsMap η) = V.W.pointsMap ηV →
      stackPointsMap liftHom η = ηV := by
    intro η hη
    apply V.W.pointsMap_embedding.injective
    exact ((hιVeq _).trans (hcomp1 η)).trans
      (((hcomp2 η).symm.trans (congrArg (stackPointsMap f.left) (hιZeq η).symm)).trans hη)
  -- Compatibility of the chart point maps with `g`.
  let fstP : StackInGroupoids.Hom (twoFibreProductStack liftHom p_V) Z.W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst liftHom p_V
  let sndP : StackInGroupoids.Hom (twoFibreProductStack liftHom p_V) (schemeStack U_V) :=
    TauCeti.Stack.twoFiberProduct.snd liftHom p_V
  have hmodZ : Pseudofunctor.StrongTrans.Modification
      (r ≫ TauCeti.Stack.twoFiberProduct.fst liftHom p_V) p_Z := eZ.hom.as
  have hmodV : Pseudofunctor.StrongTrans.Modification
      (r ≫ TauCeti.Stack.twoFiberProduct.snd liftHom p_V) (schemeStackMap g) :=
    eV.hom.as
  have hΦZs : ∀ s : U_Z, StackPoints.ofScheme p_Z s =
      stackPointsMap fstP (StackPoints.ofScheme r s) :=
    fun s => ((StackPoints.ofScheme_eq_of_modification hmodZ s).symm).trans
      (stackPointsMap_ofScheme_comp r fstP s).symm
  have hΦs2 : ∀ s : U_Z, StackPoints.ofScheme (schemeStackMap g) s =
      stackPointsMap sndP (StackPoints.ofScheme r s) :=
    fun s => ((StackPoints.ofScheme_eq_of_modification hmodV s).symm).trans
      (stackPointsMap_ofScheme_comp r sndP s).symm
  have hcompatA : ∀ s : U_Z, stackPointsMap liftHom (StackPoints.ofScheme p_Z s) =
      StackPoints.ofScheme p_V (g s) := by
    intro s
    have step1 : stackPointsMap liftHom (StackPoints.ofScheme p_Z s) =
        stackPointsMap (sndP.vcomp p_V) (StackPoints.ofScheme r s) :=
      (congrArg (stackPointsMap liftHom) (hΦZs s)).trans
        (congrFun (stackPointsMap_comp_of_iso fstP liftHom (sndP.vcomp p_V)
          (TauCeti.Stack.twoFiberProduct.iso liftHom p_V)) _)
    have step2 : stackPointsMap (sndP.vcomp p_V) (StackPoints.ofScheme r s) =
        stackPointsMap p_V (StackPoints.ofScheme (schemeStackMap g) s) :=
      ((congrFun (stackPointsMap_comp_of_iso sndP p_V (sndP.vcomp p_V) (Iso.refl _)) _).symm).trans
        (congrArg (stackPointsMap p_V) (hΦs2 s).symm)
    have step3 : stackPointsMap p_V (StackPoints.ofScheme (schemeStackMap g) s) =
        StackPoints.ofScheme p_V (g s) :=
      (stackPointsMap_ofScheme_comp (schemeStackMap g) p_V s).trans
        (StackPoints.ofScheme_precomp p_V g s)
    exact step1.trans (step2.trans step3)
  have hcompat : ∀ s : U_Z,
      (stackPointsMap f.left (Z.W.pointsMap (StackPoints.ofScheme p_Z s)) =
        V.W.pointsMap ηV) ↔ StackPoints.ofScheme p_V (g s) = ηV := by
    intro s
    have hLHS : stackPointsMap f.left (Z.W.pointsMap (StackPoints.ofScheme p_Z s)) =
        V.W.pointsMap (StackPoints.ofScheme p_V (g s)) :=
      ((congrArg (stackPointsMap f.left) (hιZeq _)).trans (hcomp2 _)).trans
        (((hcomp1 _).symm.trans
          (congrArg (stackPointsMap (V.W.inclusionOver Y).left) (hcompatA s))).trans
          (hιVeq _).symm)
    rw [hLHS]
    exact V.W.pointsMap_embedding.injective.eq_iff
  -- The fibre subtype in `|Z|` and its preimage in `U_Z`.
  let Ftype := {η : dmFiniteTypeProperStacks.points Z.W.toStack //
    stackPointsMap f.left (Z.W.pointsMap η) = V.W.pointsMap ηV}
  let Stype : Type u := {s : U_Z //
    stackPointsMap f.left (Z.W.pointsMap (StackPoints.ofScheme p_Z s)) = V.W.pointsMap ηV}
  -- Preimages of the generic point of `V` under a continuous map into `|Y|` are quasi-sober.
  have hQSpreF : ∀ {T : Type (u + 1)} [TopologicalSpace T] [QuasiSober T]
      (ψ : T → dmFiniteTypeProperStacks.points Y.X) (hψ : Continuous ψ),
      QuasiSober {t : T // ψ t = V.W.pointsMap ηV} := by
    intro T _ instQS ψ hψ
    refine (quasiSober_iff _).mpr ?_
    intro C hCirr hCclosed
    obtain ⟨E, hEclosed, hCE⟩ := isClosed_induced_iff.mp hCclosed
    have hsubE : Subtype.val '' C ⊆ E := by
      rintro _ ⟨c, hc, rfl⟩
      have hcE : c ∈ Subtype.val ⁻¹' E := hCE.symm ▸ hc
      exact hcE
    have hCirrT : IsIrreducible (Subtype.val '' C) :=
      hCirr.image _ continuous_subtypeVal.continuousOn
    obtain ⟨ξ0, hξ0⟩ := ((quasiSober_iff T).mp instQS) hCirrT.closure isClosed_closure
    have himg_eq : ψ '' (Subtype.val '' C) = {V.W.pointsMap ηV} := by
      rw [Set.image_image]
      apply Set.Subset.antisymm
      · rintro _ ⟨c, hc, rfl⟩
        exact Set.mem_singleton_iff.mpr c.property
      · obtain ⟨c, hc⟩ := hCirr.nonempty
        exact Set.singleton_subset_iff.mpr ⟨c, hc, c.property⟩
    have hψgen : IsGenericPoint (ψ ξ0) (closure ({V.W.pointsMap ηV} : Set _)) := by
      have h1 := hξ0.image hψ
      rwa [closure_image_closure hψ, himg_eq] at h1
    have hψξ0 : ψ ξ0 = V.W.pointsMap ηV := by
      have hcl : closure ({ψ ξ0} : Set _) = closure ({V.W.pointsMap ηV} : Set _) :=
        hψgen.def
      have heq : closure ({V.W.pointsMap ηV} : Set _) = Set.range V.W.pointsMap := by
        apply Set.Subset.antisymm
        · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨ηV, rfl⟩)
            V.W.pointsMap_isClosed_range
        · rintro _ ⟨θ, rfl⟩
          have hθ : θ ∈ closure ({ηV} : Set _) := by rw [hηV.def]; trivial
          have hmem := image_closure_subset_closure_image
            V.W.pointsMap_embedding.continuous (Set.mem_image_of_mem _ hθ)
          rwa [Set.image_singleton] at hmem
      have hψmem : ψ ξ0 ∈ Set.range V.W.pointsMap := by
        rw [← heq, ← hcl]
        exact subset_closure rfl
      obtain ⟨θ, hθ⟩ := hψmem
      have hθgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          θ Set.univ := by
        rw [IsGenericPoint]
        apply Set.eq_univ_of_forall
        intro θ'
        apply specializes_iff_mem_closure.mp
        apply (V.W.pointsMap_embedding.isInducing.specializes_iff (x := θ) (y := θ')).mp
        rw [hθ]
        apply specializes_iff_mem_closure.mpr
        rw [hcl, heq]
        exact ⟨θ', rfl⟩
      have hθeq : θ = ηV :=
        stackPoints_generic_eq_qs_base (V.W.toStackOver Y) hVprops θ ηV hθgen hηV
      rw [hθeq] at hθ
      exact hθ.symm
    have hξ0mem : ξ0 ∈ closure (Subtype.val '' C) := hξ0.def ▸ subset_closure rfl
    have hξ0E : ξ0 ∈ E := closure_minimal hsubE hEclosed hξ0mem
    have hξ0C : (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV}) ∈ C :=
      hCE.symm ▸ hξ0E
    refine ⟨⟨ξ0, hψξ0⟩, ?_⟩
    rw [IsGenericPoint]
    ext ⟨t, ht⟩
    constructor
    · intro htcl
      have htsp : ξ0 ⤳ t :=
        (@Topology.IsInducing.specializes_iff _ _ _ _
          (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          Subtype.val (⟨rfl⟩ : Topology.IsInducing
            (Subtype.val : {t : T // ψ t = V.W.pointsMap ηV} → T))).mpr
          (specializes_iff_mem_closure.mpr htcl)
      have htmem : t ∈ closure (Subtype.val '' C) := by
        have h1 : t ∈ closure ({ξ0} : Set T) := specializes_iff_mem_closure.mp htsp
        rwa [hξ0.def] at h1
      have htE : t ∈ E := closure_minimal hsubE hEclosed htmem
      have htE' : (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV}) ∈ Subtype.val ⁻¹' E :=
        htE
      exact hCE.symm ▸ htE'
    · intro htC
      exact specializes_iff_mem_closure.mp
        ((@Topology.IsInducing.specializes_iff _ _ _ _
          (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          Subtype.val (⟨rfl⟩ : Topology.IsInducing
            (Subtype.val : {t : T // ψ t = V.W.pointsMap ηV} → T))).mp
          (specializes_iff_mem_closure.mpr (by
            rw [hξ0.def]
            exact subset_closure ⟨⟨t, ht⟩, htC, rfl⟩)))
  have hQSpreS : ∀ {T : Type u} [TopologicalSpace T] [QuasiSober T]
      (ψ : T → dmFiniteTypeProperStacks.points Y.X) (hψ : Continuous ψ),
      QuasiSober {t : T // ψ t = V.W.pointsMap ηV} := by
    intro T _ instQS ψ hψ
    refine (quasiSober_iff _).mpr ?_
    intro C hCirr hCclosed
    obtain ⟨E, hEclosed, hCE⟩ := isClosed_induced_iff.mp hCclosed
    have hsubE : Subtype.val '' C ⊆ E := by
      rintro _ ⟨c, hc, rfl⟩
      have hcE : c ∈ Subtype.val ⁻¹' E := hCE.symm ▸ hc
      exact hcE
    have hCirrT : IsIrreducible (Subtype.val '' C) :=
      hCirr.image _ continuous_subtypeVal.continuousOn
    obtain ⟨ξ0, hξ0⟩ := ((quasiSober_iff T).mp instQS) hCirrT.closure isClosed_closure
    have himg_eq : ψ '' (Subtype.val '' C) = {V.W.pointsMap ηV} := by
      rw [Set.image_image]
      apply Set.Subset.antisymm
      · rintro _ ⟨c, hc, rfl⟩
        exact Set.mem_singleton_iff.mpr c.property
      · obtain ⟨c, hc⟩ := hCirr.nonempty
        exact Set.singleton_subset_iff.mpr ⟨c, hc, c.property⟩
    have hψgen : IsGenericPoint (ψ ξ0) (closure ({V.W.pointsMap ηV} : Set _)) := by
      have h1 := hξ0.image hψ
      rwa [closure_image_closure hψ, himg_eq] at h1
    have hψξ0 : ψ ξ0 = V.W.pointsMap ηV := by
      have hcl : closure ({ψ ξ0} : Set _) = closure ({V.W.pointsMap ηV} : Set _) :=
        hψgen.def
      have heq : closure ({V.W.pointsMap ηV} : Set _) = Set.range V.W.pointsMap := by
        apply Set.Subset.antisymm
        · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨ηV, rfl⟩)
            V.W.pointsMap_isClosed_range
        · rintro _ ⟨θ, rfl⟩
          have hθ : θ ∈ closure ({ηV} : Set _) := by rw [hηV.def]; trivial
          have hmem := image_closure_subset_closure_image
            V.W.pointsMap_embedding.continuous (Set.mem_image_of_mem _ hθ)
          rwa [Set.image_singleton] at hmem
      have hψmem : ψ ξ0 ∈ Set.range V.W.pointsMap := by
        rw [← heq, ← hcl]
        exact subset_closure rfl
      obtain ⟨θ, hθ⟩ := hψmem
      have hθgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          θ Set.univ := by
        rw [IsGenericPoint]
        apply Set.eq_univ_of_forall
        intro θ'
        apply specializes_iff_mem_closure.mp
        apply (V.W.pointsMap_embedding.isInducing.specializes_iff (x := θ) (y := θ')).mp
        rw [hθ]
        apply specializes_iff_mem_closure.mpr
        rw [hcl, heq]
        exact ⟨θ', rfl⟩
      have hθeq : θ = ηV :=
        stackPoints_generic_eq_qs_base (V.W.toStackOver Y) hVprops θ ηV hθgen hηV
      rw [hθeq] at hθ
      exact hθ.symm
    have hξ0mem : ξ0 ∈ closure (Subtype.val '' C) := hξ0.def ▸ subset_closure rfl
    have hξ0E : ξ0 ∈ E := closure_minimal hsubE hEclosed hξ0mem
    have hξ0C : (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV}) ∈ C :=
      hCE.symm ▸ hξ0E
    refine ⟨⟨ξ0, hψξ0⟩, ?_⟩
    rw [IsGenericPoint]
    ext ⟨t, ht⟩
    constructor
    · intro htcl
      have htsp : ξ0 ⤳ t :=
        (@Topology.IsInducing.specializes_iff _ _ _ _
          (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          Subtype.val (⟨rfl⟩ : Topology.IsInducing
            (Subtype.val : {t : T // ψ t = V.W.pointsMap ηV} → T))).mpr
          (specializes_iff_mem_closure.mpr htcl)
      have htmem : t ∈ closure (Subtype.val '' C) := by
        have h1 : t ∈ closure ({ξ0} : Set T) := specializes_iff_mem_closure.mp htsp
        rwa [hξ0.def] at h1
      have htE : t ∈ E := closure_minimal hsubE hEclosed htmem
      have htE' : (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV}) ∈ Subtype.val ⁻¹' E :=
        htE
      exact hCE.symm ▸ htE'
    · intro htC
      exact specializes_iff_mem_closure.mp
        ((@Topology.IsInducing.specializes_iff _ _ _ _
          (⟨ξ0, hψξ0⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          (⟨t, ht⟩ : {t : T // ψ t = V.W.pointsMap ηV})
          Subtype.val (⟨rfl⟩ : Topology.IsInducing
            (Subtype.val : {t : T // ψ t = V.W.pointsMap ηV} → T))).mp
          (specializes_iff_mem_closure.mpr (by
            rw [hξ0.def]
            exact subset_closure ⟨⟨t, ht⟩, htC, rfl⟩)))
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hψFcont : Continuous (fun η : dmFiniteTypeProperStacks.points Z.W.toStack =>
      stackPointsMap f.left (Z.W.pointsMap η)) :=
    (hcont_spm f.left).comp Z.W.pointsMap_embedding.continuous
  haveI : QuasiSober (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    stackPoints_quasiSober (Z.W.toStackOver X) hZprops
  haveI hQSF : QuasiSober Ftype :=
    hQSpreF (fun η => stackPointsMap f.left (Z.W.pointsMap η)) hψFcont
  have hΦZcont : Continuous (fun s : U_Z => StackPoints.ofScheme p_Z s) := by
    rw [continuous_def]
    intro s hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) U_Z p_Z
  haveI hQSS : QuasiSober Stype :=
    hQSpreS (fun s : U_Z => stackPointsMap f.left (Z.W.pointsMap (StackPoints.ofScheme p_Z s)))
      (hψFcont.comp hΦZcont)
  have hΦZsurj : Function.Surjective (fun s : U_Z => StackPoints.ofScheme p_Z s) := by
    intro η
    obtain ⟨y, hy⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack AV
      (stackPointsMap liftHom (η : dmFiniteTypeProperStacks.points Z.W.toStack))
    have hy' : StackPoints.ofScheme p_V y =
        stackPointsMap liftHom (η : dmFiniteTypeProperStacks.points Z.W.toStack) := by
      rw [← dmFiniteTypeProperStacks_pointOfScheme]
      exact hy
    obtain ⟨s, hs, -⟩ := pair_point (η : dmFiniteTypeProperStacks.points Z.W.toStack) y hy'
    exact ⟨s, hs⟩
  have hΦZlift : ∀ (u : U_Z) (y : dmFiniteTypeProperStacks.points Z.W.toStack),
      y ⤳ StackPoints.ofScheme p_Z u →
      ∃ u' : U_Z, u' ⤳ u ∧ StackPoints.ofScheme p_Z u' = y :=
    fun u y hy => etaleChart_lift_generization (Z.W.toStackOver X) hZprops p_Z hpZ u y hy
  letI : Preorder (dmFiniteTypeProperStacks.points Z.W.toStack) := specializationPreorder _
  letI : Preorder (StackPoints Z.W.toStack) := specializationPreorder _
  have hstrictZ : StrictMono (fun s : U_Z => StackPoints.ofScheme p_Z s) := by
    intro a b hab
    have hba : b ⤳ a := hab.le
    refine lt_of_le_not_ge (hba.map hΦZcont) fun hfa => hab.not_ge ?_
    obtain ⟨c, hcb, hc⟩ := hΦZlift b (StackPoints.ofScheme p_Z a) hfa
    have hca := etaleChart_eq_of_specializes_of_map_eq (Z.W.toStackOver X) hZprops p_Z hpZ
      c a (hcb.trans hba) hc
    exact hca ▸ hcb
  have hΦZfibre : ∀ u' u : U_Z, u' ⤳ u →
      (StackPoints.ofScheme p_Z u) ⤳ (StackPoints.ofScheme p_Z u') → u' = u := by
    intro u' u hu' hu''
    by_contra hne
    have hlt : u < u' := ⟨hu', fun hle => hne (hu'.antisymm hle).eq⟩
    exact (hstrictZ hlt).2 hu''
  have hheightZ : (((@Order.height _ (specializationPreorder _) ηZ : ℕ∞)) : WithBot ℕ∞) =
      Z.dimension := by
    have h2 := TauCeti.height_eq_topologicalKrullDim_closure_singleton
      (α := dmFiniteTypeProperStacks.points Z.W.toStack) ηZ
    have huniv : topologicalKrullDim
        (↥(Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack))) =
        topologicalKrullDim (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      IsHomeomorph.topologicalKrullDim_eq
        (⇑(Homeomorph.Set.univ (dmFiniteTypeProperStacks.points Z.W.toStack)))
        (Homeomorph.Set.univ (dmFiniteTypeProperStacks.points Z.W.toStack)).isHomeomorph
    exact h2.trans (hηZ.def.symm ▸ huniv.trans (integralClosedSubstack_points_dimension X Z))
  have hUZdim : topologicalKrullDim U_Z = Z.dimension :=
    (topologicalKrullDim_eq_height_of_generization_lift
      (fun s : U_Z => StackPoints.ofScheme p_Z s) hΦZcont ηZ
      ((Set.range_eq_univ.mpr hΦZsurj).trans hηZ.def.symm)
      (fun u y _ hy => hΦZlift u y hy) hΦZfibre).trans hheightZ
  have hFgen : @IsGenericPoint Ftype _ (⟨ηZ, hmap⟩ : Ftype) Set.univ := by
    rw [IsGenericPoint]
    apply Set.eq_univ_of_forall
    rintro ⟨η, hη⟩
    apply specializes_iff_mem_closure.mp
    apply (@Topology.IsInducing.specializes_iff _ _ _ _
      (⟨ηZ, hmap⟩ : Ftype) (⟨η, hη⟩ : Ftype) Subtype.val
      (⟨rfl⟩ : Topology.IsInducing
        (Subtype.val : Ftype → dmFiniteTypeProperStacks.points Z.W.toStack))).mp
    apply specializes_iff_mem_closure.mpr
    exact hηZ.def.symm ▸ Set.mem_univ η
  have hFdim : topologicalKrullDim Ftype =
      (((@Order.height Ftype (specializationPreorder Ftype) (⟨ηZ, hmap⟩ : Ftype) : ℕ∞)) :
        WithBot ℕ∞) := by
    have h2 := TauCeti.height_eq_topologicalKrullDim_closure_singleton
      (α := Ftype) (⟨ηZ, hmap⟩ : Ftype)
    have huniv : topologicalKrullDim (↥(Set.univ : Set Ftype)) =
        topologicalKrullDim Ftype :=
      IsHomeomorph.topologicalKrullDim_eq (⇑(Homeomorph.Set.univ Ftype))
        (Homeomorph.Set.univ Ftype).isHomeomorph
    rw [hFgen.def] at h2
    exact huniv.symm.trans h2.symm
  let qmap : Stype → Ftype := fun s => ⟨StackPoints.ofScheme p_Z s.1, s.2⟩
  have hqcont : Continuous qmap :=
    Continuous.subtype_mk (hΦZcont.comp continuous_subtypeVal) _
  have hqsurj : Function.Surjective qmap := by
    rintro ⟨η, hη⟩
    obtain ⟨y, hy⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack AV
      (stackPointsMap liftHom η)
    have hy' : StackPoints.ofScheme p_V y = stackPointsMap liftHom η := by
      rw [← dmFiniteTypeProperStacks_pointOfScheme]
      exact hy
    obtain ⟨s, hs, -⟩ := pair_point η y hy'
    exact ⟨⟨s, by rw [hs]; exact hη⟩, Subtype.ext hs⟩
  have hqrange : Set.range qmap = closure ({(⟨ηZ, hmap⟩ : Ftype)} : Set Ftype) :=
    (Set.range_eq_univ.mpr hqsurj).trans hFgen.def.symm
  have hqlift : ∀ (s : Stype) (η : Ftype),
      η ∈ closure ({(⟨ηZ, hmap⟩ : Ftype)} : Set Ftype) → η ⤳ qmap s →
      ∃ s' : Stype, s' ⤳ s ∧ qmap s' = η := by
    intro s η _ hηs
    have hval : η.1 ⤳ StackPoints.ofScheme p_Z s.1 :=
      (@Topology.IsInducing.specializes_iff _ _ _ _ η (qmap s) Subtype.val
        (⟨rfl⟩ : Topology.IsInducing
          (Subtype.val : Ftype → dmFiniteTypeProperStacks.points Z.W.toStack))).mpr hηs
    obtain ⟨s', hs'1, hs'2⟩ := hΦZlift s.1 η.1 hval
    refine ⟨⟨s', by rw [hs'2]; exact η.2⟩, ?_, ?_⟩
    · exact (@Topology.IsInducing.specializes_iff _ _ _ _
        (⟨s', by rw [hs'2]; exact η.2⟩ : Stype) s Subtype.val
        (⟨rfl⟩ : Topology.IsInducing
          (Subtype.val : Stype → U_Z))).mp hs'1
    · exact Subtype.ext hs'2
  have hqfibre : ∀ s' s : Stype, s' ⤳ s → qmap s ⤳ qmap s' → s' = s := by
    intro s' s h1 h2
    apply Subtype.ext
    apply hΦZfibre s'.1 s.1
    · exact (@Topology.IsInducing.specializes_iff _ _ _ _ s' s Subtype.val
        (⟨rfl⟩ : Topology.IsInducing (Subtype.val : Stype → U_Z))).mpr h1
    · exact (@Topology.IsInducing.specializes_iff _ _ _ _ (qmap s) (qmap s') Subtype.val
        (⟨rfl⟩ : Topology.IsInducing
          (Subtype.val : Ftype → dmFiniteTypeProperStacks.points Z.W.toStack))).mpr h2
  have hdimS : topologicalKrullDim Stype =
      (((@Order.height Ftype (specializationPreorder Ftype) (⟨ηZ, hmap⟩ : Ftype) : ℕ∞)) :
        WithBot ℕ∞) :=
    topologicalKrullDim_eq_height_of_generization_lift qmap hqcont (⟨ηZ, hmap⟩ : Ftype)
      hqrange hqlift hqfibre
  -- Heights in the chart preimage are fibre heights.
  obtain ⟨dz, hdz⟩ := integralClosedSubstack_dimension_eq_natCast Z
  obtain ⟨dv, hdv⟩ := integralClosedSubstack_dimension_eq_natCast V
  have hdz' : Z.dimension = ((dz : ℕ∞) : WithBot ℕ∞) := by simpa using hdz
  have hdv' : V.dimension = ((dv : ℕ∞) : WithBot ℕ∞) := by simpa using hdv
  letI : Preorder Stype := specializationPreorder _
  have hStype_le_iff : ∀ {a b : Stype},
      @LE.le Stype (specializationPreorder Stype).toLE a b ↔ a.1 ≤ b.1 := by
    intro a b
    have hpre : specializationPreorder Stype =
        Subtype.preorder (fun s : U_Z =>
          stackPointsMap f.left (Z.W.pointsMap (StackPoints.ofScheme p_Z s)) =
            V.W.pointsMap ηV) :=
      specializationPreorder_subtype _
    show @LE.le Stype (specializationPreorder Stype).toLE a b ↔ a.1 ≤ b.1
    rw [hpre]
    exact Iff.rfl
  have hheightS : ∀ s : Stype, @Order.height Stype (specializationPreorder Stype) s =
      Order.height (g.asFiber s.1) := by
    intro s
    have hsV : StackPoints.ofScheme p_V (g s.1) = ηV := (hcompat s.1).mp s.2
    have hfibe : ∀ t : Stype, @LE.le Stype (specializationPreorder Stype).toLE t s →
        g t.1 = g s.1 := by
      intro t ht
      have ht' : s.1 ⤳ t.1 :=
        AlgebraicGeometry.Scheme.le_iff_specializes.mp (hStype_le_iff.mp ht)
      have hgs : g s.1 ⤳ g t.1 := ht'.map g.continuous
      have heq : StackPoints.ofScheme p_V (g s.1) = StackPoints.ofScheme p_V (g t.1) := by
        rw [hsV, (hcompat t.1).mp t.2]
      exact (etaleChart_eq_of_specializes_of_map_eq (V.W.toStackOver Y) hVprops p_V hpV
        (g s.1) (g t.1) hgs heq).symm
    have hind : Topology.IsInducing (⇑(g.fiberι (g s.1))) :=
      (g.fiberι (g s.1)).isEmbedding.isInducing
    have hfib : ∀ t : Set.Iic s, ∃ ξ : (g.fiber (g s.1)),
        (g.fiberι (g s.1)).base ξ = t.1.1 := by
      intro t
      have hmem : t.1.1 ∈ Set.range (g.fiberι (g s.1)) := by
        rw [Scheme.Hom.range_fiberι]
        exact hfibe t.1 (Set.mem_Iic.mp t.2)
      exact hmem
    let φ : Set.Iic s → Set.Iic (g.asFiber s.1) := fun t => ⟨Classical.choose (hfib t), by
      have ht1 : @LE.le Stype (specializationPreorder Stype).toLE t.1 s :=
        Set.mem_Iic.mp t.2
      have h1 : s.1 ⤳ t.1.1 :=
        AlgebraicGeometry.Scheme.le_iff_specializes.mp (hStype_le_iff.mp ht1)
      have h2 : (⇑(g.fiberι (g s.1)) (g.asFiber s.1)) ⤳
          (⇑(g.fiberι (g s.1)) (Classical.choose (hfib t))) := by
        rw [Scheme.Hom.fiberι_asFiber]
        exact (Classical.choose_spec (hfib t)).symm ▸ h1
      exact (@Topology.IsInducing.specializes_iff _ _ _ _ (g.asFiber s.1)
        (Classical.choose (hfib t)) _ hind).mp h2⟩
    let ψ : Set.Iic (g.asFiber s.1) → Set.Iic s := fun ξ =>
      ⟨⟨(g.fiberι (g s.1)).base ξ.1, by
        have hgξ : g ((g.fiberι (g s.1)).base ξ.1) = g s.1 := by
          have hmem : (g.fiberι (g s.1)).base ξ.1 ∈
              Set.range (g.fiberι (g s.1)) := ⟨ξ.1, rfl⟩
          rw [Scheme.Hom.range_fiberι] at hmem
          exact hmem
        exact (hcompat _).mpr (hgξ.symm ▸ hsV)⟩, by
        have h1 : g.asFiber s.1 ⤳ ξ.1 :=
          AlgebraicGeometry.Scheme.le_iff_specializes.mp (Set.mem_Iic.mp ξ.2)
        have h2 : (⇑(g.fiberι (g s.1)) (g.asFiber s.1)) ⤳
            (⇑(g.fiberι (g s.1)) ξ.1) :=
          (@Topology.IsInducing.specializes_iff _ _ _ _ (g.asFiber s.1) ξ.1 _ hind).mpr h1
        rw [Scheme.Hom.fiberι_asFiber] at h2
        exact (@Topology.IsInducing.specializes_iff _ _ _ _ s
          (⟨(g.fiberι (g s.1)).base ξ.1, by
            have hgξ : g ((g.fiberι (g s.1)).base ξ.1) = g s.1 := by
              have hmem : (g.fiberι (g s.1)).base ξ.1 ∈
                  Set.range (g.fiberι (g s.1)) := ⟨ξ.1, rfl⟩
              rw [Scheme.Hom.range_fiberι] at hmem
              exact hmem
            exact (hcompat _).mpr (hgξ.symm ▸ hsV)⟩ : Stype) Subtype.val
          (⟨rfl⟩ : Topology.IsInducing (Subtype.val : Stype → U_Z))).mp h2⟩
    have hIic : @OrderIso (Set.Iic s) (Set.Iic (g.asFiber s.1))
        (Subtype.preorder fun x : Stype => x ∈ Set.Iic s).toLE
        (Subtype.preorder fun x : (g.fiber (g s.1)) =>
          x ∈ Set.Iic (g.asFiber s.1)).toLE :=
      { toEquiv :=
        { toFun := φ
          invFun := ψ
          left_inv := fun t => Subtype.ext (Subtype.ext (Classical.choose_spec (hfib t)))
          right_inv := fun ξ => Subtype.ext
            ((g.fiberι (g s.1)).isEmbedding.injective
              (Classical.choose_spec (hfib (ψ ξ)))) }
        map_rel_iff' := by
          intro a b
          have hφspec : ∀ t : Set.Iic s,
              ⇑(g.fiberι (g s.1)) (φ t).1 = t.1.1 :=
            fun t => Classical.choose_spec (hfib t)
          constructor
          · intro h
            have hb1 : (φ a).1 ≤ (φ b).1 := h
            have hb2 : (φ b).1 ⤳ (φ a).1 :=
              AlgebraicGeometry.Scheme.le_iff_specializes.mp hb1
            have hb3 : (⇑(g.fiberι (g s.1)) (φ b).1) ⤳
                (⇑(g.fiberι (g s.1)) (φ a).1) := hb2.map hind.continuous
            rw [hφspec b, hφspec a] at hb3
            have haU : a.1.1 ≤ b.1.1 :=
              AlgebraicGeometry.Scheme.le_iff_specializes.mpr hb3
            have ha1 : @LE.le Stype (specializationPreorder Stype).toLE a.1 b.1 :=
              hStype_le_iff.mpr haU
            exact ha1
          · intro h
            have ha1 : @LE.le Stype (specializationPreorder Stype).toLE a.1 b.1 := h
            have hb1 : b.1.1 ⤳ a.1.1 :=
              AlgebraicGeometry.Scheme.le_iff_specializes.mp (hStype_le_iff.mp ha1)
            have hb2 : (φ b).1 ⤳ (φ a).1 := by
              apply (@Topology.IsInducing.specializes_iff _ _ _ _ (φ b).1 (φ a).1 _
                hind).mp
              rw [hφspec b, hφspec a]
              exact hb1
            have hb3 : (φ a).1 ≤ (φ b).1 :=
              AlgebraicGeometry.Scheme.le_iff_specializes.mpr hb2
            exact hb3 }
    have hcoe : (((@Order.height Stype (specializationPreorder Stype) s : ℕ∞)) :
        WithBot ℕ∞) = ((Order.height (g.asFiber s.1) : ℕ∞) : WithBot ℕ∞) :=
      calc (((@Order.height Stype (specializationPreorder Stype) s : ℕ∞)) : WithBot ℕ∞)
          = Order.krullDim (Set.Iic s) :=
            @Order.height_eq_krullDim_Iic Stype (specializationPreorder Stype) s
        _ = Order.krullDim (Set.Iic (g.asFiber s.1)) :=
            Order.krullDim_eq_of_orderIso hIic
        _ = ((Order.height (g.asFiber s.1) : ℕ∞) : WithBot ℕ∞) :=
            (@Order.height_eq_krullDim_Iic _ _ _).symm
    exact WithBot.coe_eq_coe.mp hcoe
  have hdimU : topologicalKrullDim U_Z = Order.krullDim U_Z := by
    change Order.krullDim (TopologicalSpace.IrreducibleCloseds U_Z) = Order.krullDim U_Z
    exact Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U_Z))
  have hheightU_le : ∀ t : U_Z, Order.height t ≤ (dz : ℕ∞) := by
    intro t
    apply WithBot.coe_le_coe.mp
    rw [← hdz', ← hUZdim, hdimU]
    exact Order.height_le_krullDim t
  have hheightV_of : ∀ y : U_V, StackPoints.ofScheme p_V y = ηV →
      Order.height y = (dv : ℕ∞) := by
    intro y hy
    apply WithBot.coe_eq_coe.mp
    exact (etaleChart_generic_height K V U_V p_V sV hpV hsV y
      (by rw [hy]; exact hηV)).trans hdv'
  have hxdz : Order.height x = (dz : ℕ∞) :=
    WithBot.coe_eq_coe.mp (hxdim.trans hdz')
  have hSbound : ∀ s : Stype, @Order.height Stype (specializationPreorder Stype) s ≤
      Order.height (g.asFiber x) := by
    intro s
    rw [hheightS s]
    have hfs := TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber K g s.1
    have hgs : Order.height (g s.1) = (dv : ℕ∞) :=
      hheightV_of _ ((hcompat s.1).mp s.2)
    have hgx : Order.height (g x) = (dv : ℕ∞) :=
      hheightV_of _ (hxV.trans hliftηZ)
    have hle : Order.height s.1 ≤ Order.height x := hxdz.symm ▸ hheightU_le s.1
    have hle2 : (dv : ℕ∞) + Order.height (g.asFiber s.1) ≤
        (dv : ℕ∞) + Order.height (g.asFiber x) := by
      nth_rewrite 1 [← hgs]
      nth_rewrite 1 [← hgx]
      rw [← hfs, ← hformula]
      exact hle
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top dv)).mp hle2
  have hxS : StackPoints.ofScheme p_Z x ∈ {η | stackPointsMap f.left (Z.W.pointsMap η) =
      V.W.pointsMap ηV} := by
    rw [hxZ]
    exact hmap
  have hStop : topologicalKrullDim Stype =
      ((Order.height (g.asFiber x) : ℕ∞) : WithBot ℕ∞) := by
    have hiSup := TauCeti.topologicalKrullDim_eq_iSup_height Stype
    apply le_antisymm
    · rw [hiSup]
      exact iSup_le fun s => WithBot.coe_le_coe.mpr (hSbound s)
    · rw [hiSup]
      have hle := le_iSup (fun s : Stype =>
        (((@Order.height Stype (specializationPreorder Stype) s : ℕ∞)) : WithBot ℕ∞))
        (⟨x, by rw [hxZ]; exact hmap⟩ : Stype)
      rw [hheightS (⟨x, by rw [hxZ]; exact hmap⟩ : Stype)] at hle
      exact hle
  have hFtop : topologicalKrullDim Ftype =
      ((Order.height (g.asFiber x) : ℕ∞) : WithBot ℕ∞) :=
    hFdim.trans (hdimS.symm.trans hStop)
  have hZeq : Z.dimension = V.dimension +
      ((Order.height (g.asFiber x) : ℕ∞) : WithBot ℕ∞) := by
    have h := congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hformula
    rw [WithBot.coe_add, hxdim, hydim] at h
    exact h
  exact hZeq.trans (congrArg (V.dimension + ·) hFtop).symm

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A point of the fibre-product atlas mapping to the generic points of both `Z` and `V`:
second step of `dm_stack_flat_inverse_image_fibre_chart`. Flatness of `f` is used through
domination of a component over `V`, and the prescribed chart `p_V` is required to meet the
generic point of `V`. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_chart_generic"]
theorem flat_inverse_image_fibre_chart_generic
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hsV : LocallyOfFiniteType sV)
    (hVgen : ∃ y : U_V,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ)
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (hpZ : IsRepresentableWith (HoldsViaSome @Etale) p_Z)
    (hUnoeth : IsLocallyNoetherian U_Z)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K)) (hsZ : LocallyOfFiniteType sZ)
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSurj : IsRepresentableWith (HoldsViaSome @Surjective) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (heq : g ≫ sV = sZ)
    (hgLFT : LocallyOfFiniteType g) (hgLFP : LocallyOfFinitePresentation g) :
    ∃ x : U_Z,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V (g x)) Set.univ := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := by infer_instance
  -- The induced map `Z -> V` and its map on points.
  let φ : StackInGroupoids.Hom Z.W.toStack Y.X := (Z.W.inclusionOver X).left.vcomp f.left
  have hφmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T ((φ.app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hZ.1 T w.obj w.property
  let rlift := Z.W.liftOver V.W f hφmem
  let liftHom : StackInGroupoids.Hom Z.W.toStack V.W.toStack := rlift.left
  have hfac : rlift.left.vcomp (V.W.inclusionOver Y).left = φ :=
    V.W.lift_comp_inclusion φ hφmem
  have hZdom : ∀ (W : ClosedSubstack Y.X), W ≤ V.W →
      V.W ≤ W ∨ ¬ IsContainedInInverseImage f.left W Z.W :=
    fun W hW => flat_components_dominate hX hY f hf V Z hZ W hW
  obtain ⟨gφ, hgφcont, hgφ⟩ := exists_continuous_points_map_mk φ
  obtain ⟨ιV, hιV, hιVmk⟩ := V.W.exists_isClosedEmbedding_points
  obtain ⟨ηZ, hηZ⟩ := integral_points_generic Z
  -- The image of the generic point of `Z` in `|Y|`; its closure is the integral `W` below.
  let C : Set (dmFiniteTypeProperStacks.points Y.X) := closure ({gφ ηZ} : Set _)
  have hC : ∀ x, gφ x ∈ C := by
    intro x
    have h := image_closure_subset_closure_image (s := {ηZ}) hgφcont
    rw [Set.image_singleton, hηZ.def] at h
    exact h (Set.mem_image_of_mem gφ (Set.mem_univ x))
  obtain ⟨Wsub, hWsub⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY C
    isClosed_closure isIrreducible_singleton.closure
  have hZW : IsContainedInInverseImage f.left Wsub.W Z.W := by
    refine (isContainedInInverseImage_iff _ _ _).mpr fun T x hx =>
      (inverseImage_prop_iff f.left Wsub.W.objects T x).mpr ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Z φ Wsub.W (fun a =>
      (hWsub ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
        (hgφ a ▸ hC (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T ⟨x, hx⟩
  obtain ⟨⟨L1, hL1, a⟩, haη⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from ηZ)
  let b : V.W.toStack.toSchPseudofunctor.obj (.mk (op L1)) :=
    (rlift.left.app ⟨op L1⟩).toFunctor.obj a
  have hb : b.obj = (φ.app ⟨op L1⟩).toFunctor.obj a :=
    congrArg (fun ψ : StackInGroupoids.Hom Z.W.toStack Y.X =>
      (ψ.app ⟨op L1⟩).toFunctor.obj a) hfac
  let v1 : dmFiniteTypeProperStacks.points V.W.toStack := Quot.mk _ ⟨L1, hL1, b⟩
  have hv1 : ιV v1 = gφ ηZ := by
    refine (hιVmk ⟨L1, hL1, b⟩).trans ?_
    refine Eq.trans ?_ ((hgφ ⟨L1, hL1, a⟩).symm.trans (congrArg gφ haη))
    exact congrArg (fun y => (Quot.mk _ ⟨L1, hL1, y⟩ : StackPoints Y.X)) hb
  have hCV : C ⊆ Set.range ιV :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨v1, hv1⟩) hιV.isClosed_range
  have hWV : Wsub.W ≤ V.W := by
    refine ClosedSubstack.le_iff.mpr fun T x hx =>
      IntegralClosedSubstack.map_mem_of_fieldPoints Wsub (Wsub.W.inclusionOver Y).left V.W
        (fun c => ?_) T ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hCV ((hWsub ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    exact V.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S, hS, d.obj⟩
      (hq.symm.trans ((congrArg ιV hd.symm).trans (hιVmk ⟨S, hS, d⟩))) d.property
  have hVW : V.W ≤ Wsub.W := (hZdom Wsub.W hWV).resolve_right (fun h => h hZW)
  -- Flat domination: the image of the generic point of `Z` is the generic point of `V`.
  have hv1gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      v1 Set.univ := by
    rw [IsGenericPoint, hιV.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hv1]
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    have hq : ιV q ∈ C := by
      rw [(congrArg ιV hd.symm).trans (hιVmk ⟨S, hS, d⟩)]
      exact (hWsub ⟨S, hS, d.obj⟩).mp (ClosedSubstack.le_iff.mp hVW _ _ d.property)
    exact hq
  -- The field point of `V` at the residue field of `y`.
  obtain ⟨y, hy⟩ := hVgen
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
  have hygen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (Quot.mk _ ⟨Spec (U_V.residueField y),
        ⟨U_V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, cy⟩ :
        StackPoints V.W.toStack) Set.univ := hcy_eq ▸ hy
  -- Both image points are generic in `|V|`, hence equal; take a common field model.
  have hveq : (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) =
      Quot.mk _ ⟨Spec (U_V.residueField y),
        ⟨U_V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, cy⟩ :=
    stackPoints_generic_eq_qs_base (V.W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y V) _ _ hv1gen hygen
  obtain ⟨L, hL, i, j, ⟨eV⟩⟩ := stackPoints_exact.mp hveq
  -- Pull both field points back to the common field `L` and pair them in the fibre product.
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
    haL ≪≫ eV ≪≫ hdU.symm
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
  obtain ⟨x, hx⟩ := smoothAtlas_pointOfScheme_surjective _ Aatlas ξP
  have hx' : StackPoints.ofScheme r x = ξP := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hx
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
        (V.W.toStack.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫ hdU ≪≫ eV.symm
  have hmodZ : Pseudofunctor.StrongTrans.Modification
      (r ≫ TauCeti.Stack.twoFiberProduct.fst liftHom p_V) p_Z := _eZ.hom.as
  have hmodV : Pseudofunctor.StrongTrans.Modification
      (r ≫ TauCeti.Stack.twoFiberProduct.snd liftHom p_V) (schemeStackMap g) :=
    _eV.hom.as
  refine ⟨x, ?_, ?_⟩
  · rw [dmFiniteTypeProperStacks_pointOfScheme]
    have eZ1 : StackPoints.ofScheme p_Z x = StackPoints.ofScheme (r.vcomp fstP) x :=
      (StackPoints.ofScheme_eq_of_modification hmodZ x).symm
    have eZ2 : StackPoints.ofScheme (r.vcomp fstP) x =
        stackPointsMap fstP (StackPoints.ofScheme r x) :=
      (stackPointsMap_ofScheme_comp r fstP x).symm
    have eZ3 : stackPointsMap fstP (StackPoints.ofScheme r x) =
        (Quot.mk _ ⟨L1, hL1, a⟩ : StackPoints Z.W.toStack) :=
      (congrArg (stackPointsMap fstP) hx').trans (hfstξ.trans haLeq)
    have h1 : StackPoints.ofScheme p_Z x =
        (Quot.mk _ ⟨L1, hL1, a⟩ : StackPoints Z.W.toStack) :=
      eZ1.trans (eZ2.trans eZ3)
    rw [h1, haη]
    exact hηZ
  · rw [dmFiniteTypeProperStacks_pointOfScheme]
    have eV1 : StackPoints.ofScheme p_V (g x) =
        StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) x :=
      (StackPoints.ofScheme_precomp p_V g x).symm
    have eV2 : StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) x =
        stackPointsMap p_V (StackPoints.ofScheme (schemeStackMap g) x) :=
      (stackPointsMap_ofScheme_comp (schemeStackMap g) p_V x).symm
    have eV3 : StackPoints.ofScheme (schemeStackMap g) x =
        stackPointsMap sndP (StackPoints.ofScheme r x) := by
      rw [← StackPoints.ofScheme_eq_of_modification hmodV x]
      exact (stackPointsMap_ofScheme_comp r sndP x).symm
    have eV4 : StackPoints.ofScheme ((schemeStackMap g).vcomp p_V) x =
        (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) :=
      eV2.trans ((congrArg (stackPointsMap p_V) eV3).trans
        ((congrArg (stackPointsMap p_V) (congrArg (stackPointsMap sndP) hx')).trans
          ((congrArg (stackPointsMap p_V) hsndξ).trans (hpVξ.trans hpVdUeq))))
    have h2 : StackPoints.ofScheme p_V (g x) =
        (Quot.mk _ ⟨L1, hL1, b⟩ : StackPoints V.W.toStack) :=
      eV1.trans eV4
    rw [h2]
    exact hv1gen

end HodgeAtoms.Stack

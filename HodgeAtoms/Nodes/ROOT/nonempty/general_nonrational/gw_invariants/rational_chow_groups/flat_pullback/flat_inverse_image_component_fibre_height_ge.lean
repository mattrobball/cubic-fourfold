module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_atlas_point_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field_ge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimensionAux
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilySubscheme
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Fibre height lower bound for an inverse-image component over a field: a point of
`Z` maximal in its fibre over a point of `V` under the lift `Z ⟶ V` has height at
least `n` in that fibre subtype. Step of `flat_inverse_image_fibre_height_eq`. -/
@[blueprint "flat_inverse_image_component_fibre_height_ge"]
theorem flatInverseImageComponent_fibre_height_ge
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
    (liftZV : StackInGroupoids.Hom Z.W.toStack V.W.toStack)
    (hlift : liftZV ≫ (V.W.inclusionOver Y).left =
      (Z.W.inclusionOver X).left ≫ f.left) :
    ∀ (v : StackPoints V.W.toStack) (z : StackPoints Z.W.toStack)
      (hz : stackPointsMap liftZV z = v),
      (∀ z' : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v},
        z' ⤳ (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) →
          z' = ⟨z, hz⟩) →
      (n : ℕ∞) ≤ @Order.height _ (specializationPreorder _)
        (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) := by
  classical
  intro v z hz hmax
  -- Dimension of `Z` is exactly `k + n`.
  have hknn : Int.toNat (k + (n : ℤ)) = Int.toNat k + n := by
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have h : Int.toNat (k + (n : ℤ)) = Int.toNat k + Int.toNat (n : ℤ) :=
      Int.toNat_add hk hn0
    rwa [Int.toNat_natCast] at h
  have hdimZge := flat_pullback_dimension_ge K hX hY f hf n hn k V hV hk Z hZ
  have hdimZle := flatPullbackSubstackDimensionLe K hX hY f hf n hn k V hV hk Z hZ.1
  rw [hknn] at hdimZge hdimZle
  have hdimZ : Z.dimension = ((Int.toNat k + n : ℕ) : WithBot ℕ∞) := by
    apply le_antisymm hdimZle
    simpa using hdimZge
  -- Chart setup: atlas `t : T ⟶ V`, atlas `p : U ⟶ X ×_Y T`, scheme map `g : U ⟶ T`.
  obtain ⟨T, t, htE, htS⟩ := V.etaleAtlas_exists
  have hVprops := closedSubstack_inherits_stack_properties Y V
  obtain ⟨hVdm, _hVsep, hVft⟩ := hVprops
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  obtain ⟨_, A0, _hqc, hlft0⟩ := hVft
  let AT : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := T
      map := t
      isSmooth := hEtaleToSmooth t htE
      isSurjective := htS }
  let sT : T ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver Y).str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hlftT : LocallyOfFiniteType sT :=
    finite_type_atlas_lft_transfer _ hVdm.isAlgebraicStack A0 AT hlft0
  have hTnoeth : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  have hTdim : topologicalKrullDim T = V.dimension := V.dimension_eq_atlas T t htE htS
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    t.vcomp (V.W.inclusionOver Y).left
  obtain ⟨⟨U, p, hpE, hpS⟩, _hPureAll⟩ := hn T tY
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  obtain ⟨A0X, _hAqc, hlftA0X⟩ := hX.2.2.exists_atlas
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
    ⟨hX.2.2.isAlgebraicStack, A0X, hlftA0X⟩
  let Wst : StackOver T :=
    ⟨twoFibreProductStack f.left tY, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY⟩
  have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Wst := by
    simpa [Wst] using
      (stackBaseChange_locallyOfFiniteType f hXlft hY.1.isAlgebraicStack tY)
  let AU : SmoothAtlas Wst.X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hEtaleToSmooth p hpE
      isSurjective := hpS }
  have hlftW : LocallyOfFiniteType (Wst.atlasStr AU) :=
    (finite_type_atlas_criterion Wst hWlft.1).1.mpr hWlft AU
  have hWstr_eq : Wst.atlasStr AU = g := by
    have hg_eq : yoneda.map g = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) :=
      yoneda.map_preimage _
    have h := congrArg (fun τ : yoneda.obj U ⟶ yoneda.obj T => (τ.app (op U)) (𝟙 U)) hg_eq
    change 𝟙 U ≫ g = Wst.atlasStr AU at h
    rw [Category.id_comp] at h
    exact h.symm
  have hlftg : LocallyOfFiniteType g := hWstr_eq ▸ hlftW
  let sU : U ⟶ Spec (CommRingCat.of K) := g ≫ sT
  have hlftU : LocallyOfFiniteType sU := by
    haveI : LocallyOfFiniteType g := hlftg
    haveI : LocallyOfFiniteType sT := hlftT
    infer_instance
  -- The comparison `φ : X ×_Y T ⟶ X ×_Y V` and the refined atlas `q = p ≫ φ`.
  obtain ⟨φ, αiso, βiso, hφcomp⟩ :=
    flatPullbackPhiLift f.left (V.W.inclusionOver Y).left t
  have hFgroup : IsGroupoidValued X.X.toSchPseudofunctor :=
    fun S => X.X.isGroupoid S
  obtain ⟨hφE, hφS⟩ := flatPullbackPhiRep f.left (V.W.inclusionOver Y).left t
    hFgroup htE htS φ αiso βiso hφcomp
  let q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left) :=
    p.vcomp φ
  have hqE : IsRepresentableWith (HoldsViaSome @Etale) q :=
    compositionRepresentableEtale p φ hpE hφE
  have hqS : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    compositionRepresentableSurjective p φ hpE hpS hφS
  -- Pull back `Z` along `q`: closed subscheme `i : B_Z ↪ U`, atlas `q_Z : B_Z ⟶ Z`.
  obtain ⟨B_Z, i, hi, _hBred, q_Z, hqZE, hqZS, hqEq, _hpb, _hgeneric⟩ :=
    closed_substack_etale_pullback f V Z hZ.1 U q hqE hqS
  have hZprops := closedSubstack_inherits_stack_properties X Z
  -- Lift `z` to a point `bz` of the atlas `B_Z`.
  obtain ⟨bz, hbz⟩ : ∃ bz : B_Z, StackPoints.ofScheme q_Z bz = z := by
    let AZ : SmoothAtlas Z.W.toStack.toSchPseudofunctor :=
      { U := B_Z
        map := q_Z
        isSmooth := hEtaleToSmooth q_Z hqZE
        isSurjective := hqZS }
    obtain ⟨bz, hbz⟩ := smoothAtlas_pointOfScheme_surjective Z.W.toStack AZ z
    exact ⟨bz, hbz⟩
  haveI : T0Space (StackPoints Z.W.toStack) :=
    integralClosedSubstack_points_t0Space hX Z
  -- Compatibility of the two routes `B_Z ⟶ V`: through `liftZV` and through `g`.
  have hg_eq : yoneda.map g = homOfStrongTrans (X := yoneda.obj U)
      (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) :=
    yoneda.map_preimage _
  have hcompat := inverseImageAtlasPointCompatibility f V Z liftZV hlift t p φ αiso i q_Z hqEq
    g hg_eq
  let Fm : B_Z ⟶ T := i ≫ g
  have hcontq : Continuous (StackPoints.ofScheme q_Z) := by
    rw [continuous_def]
    intro s hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) B_Z q_Z
  -- Maximality of `z` transfers to `bz` in the `Fm`-fibre.
  have hmaxB : ∀ bz' : B_Z, Fm bz' = Fm bz → bz' ⤳ bz → bz' = bz := by
    intro bz' hF hsp
    have hspZ : StackPoints.ofScheme q_Z bz' ⤳ z := by
      rw [← hbz]
      exact hsp.map hcontq
    have hmap : stackPointsMap liftZV (StackPoints.ofScheme q_Z bz') = v := by
      have h1 : g (i bz') = g (i bz) := hF
      rw [hcompat bz', h1, ← hcompat bz, hbz]
      exact hz
    have hsub : (⟨StackPoints.ofScheme q_Z bz', hmap⟩ :
        {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) ⤳ ⟨z, hz⟩ := by
      show (⟨StackPoints.ofScheme q_Z bz', hmap⟩ :
          ↥{ξ : StackPoints Z.W.toStack | stackPointsMap liftZV ξ = v}) ⤳ ⟨z, hz⟩
      exact Topology.IsInducing.subtypeVal.specializes_iff.mp hspZ
    have hz' : StackPoints.ofScheme q_Z bz' = z :=
      congrArg Subtype.val (hmax _ hsub)
    exact etaleAtlas_eq_of_specializes_of_map_eq (Z.W.toStackOver X) hZprops
      q_Z hqZE bz' bz hsp (hz'.trans hbz.symm)
  -- The irreducible component of `B_Z` through `bz`, as a reduced subscheme.
  let Cset : Set B_Z := irreducibleComponent bz
  have hbzC : bz ∈ Cset := mem_irreducibleComponent
  have hCmem : Cset ∈ irreducibleComponents B_Z :=
    irreducibleComponent_mem_irreducibleComponents bz
  let Csc : Scheme.{u} :=
    (Scheme.IdealSheafData.vanishingIdeal ⟨Cset, isClosed_irreducibleComponent⟩).subscheme
  let ιC : Csc ⟶ B_Z :=
    (Scheme.IdealSheafData.vanishingIdeal ⟨Cset, isClosed_irreducibleComponent⟩).subschemeι
  obtain ⟨bc, hbc⟩ : ∃ bc : Csc, ιC bc = bz := by
    have hmem : bz ∈ Set.range ιC.base := by
      show bz ∈ Set.range
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨Cset, isClosed_irreducibleComponent⟩).subschemeι.base
      rw [Stacks.AlgebraicGeometry.range_vanishingIdeal_subschemeι]
      exact hbzC
    obtain ⟨bc, hbc⟩ := hmem
    exact ⟨bc, hbc⟩
  -- Generic point of the component, and its height.
  obtain ⟨η, hη⟩ := QuasiSober.sober hCmem.1
    (isClosed_of_mem_irreducibleComponents _ hCmem)
  have hηgen : η ∈ genericPoints B_Z := by
    change closure ({η} : Set B_Z) ∈ irreducibleComponents B_Z
    rw [hη]
    exact hCmem
  have hheightη : Order.height η = ((Int.toNat k + n : ℕ) : ℕ∞) :=
    atlas_generic_point_height K Z (Int.toNat k + n) hdimZ B_Z q_Z hqZE hqZS η hηgen
  obtain ⟨ηc, hηc⟩ : ∃ ηc : Csc, ιC ηc = η := by
    have hmem : η ∈ Set.range ιC.base := by
      show η ∈ Set.range
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨Cset, isClosed_irreducibleComponent⟩).subschemeι.base
      rw [Stacks.AlgebraicGeometry.range_vanishingIdeal_subschemeι, ← hη]
      exact subset_closure (Set.mem_singleton η)
    obtain ⟨ηc, hηc⟩ := hmem
    exact ⟨ηc, hηc⟩
  have hηcgen : closure ({ηc} : Set Csc) = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      rw [← specializes_iff_mem_closure,
        ← ιC.isEmbedding.isInducing.specializes_iff, hηc, specializes_iff_mem_closure, hη]
      show ιC x ∈ Cset
      have h1 : ιC x ∈ Set.range
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨Cset, isClosed_irreducibleComponent⟩).subschemeι.base := ⟨x, rfl⟩
      rwa [Stacks.AlgebraicGeometry.range_vanishingIdeal_subschemeι] at h1
  haveI : IrreducibleSpace Csc :=
    { isPreirreducible_univ := by
        rw [← hηcgen]
        exact isIrreducible_singleton.closure.isPreirreducible
      toNonempty := ⟨ηc⟩ }
  have hdimC : topologicalKrullDim Csc = ((Int.toNat k + n : ℕ) : WithBot ℕ∞) := by
    have h1 : (Order.height ηc : WithBot ℕ∞) = topologicalKrullDim Csc :=
      IsGenericPoint.height_eq_topologicalKrullDim
        (show IsGenericPoint ηc Set.univ from hηcgen)
    have h2 : Order.height ηc = Order.height η := by
      rw [← hηc]
      exact (Scheme.Hom.height_apply_eq_height ιC ηc).symm
    rw [h2, hheightη] at h1
    exact h1.symm
  -- Maximality of `bc` in its `F_C`-fibre, where `F_C : Csc ⟶ T` is the chart map.
  let F_C : Csc ⟶ T := ιC ≫ Fm
  have hmaxC : ∀ x' : Csc, F_C x' = F_C bc → x' ⤳ bc → x' = bc := by
    intro x' hFx hx
    have h1 : ιC x' ⤳ bz := by
      rw [← hbc]
      exact hx.map ιC.continuous
    have h2 : Fm (ιC x') = Fm bz := by
      have h3 : Fm (ιC x') = F_C x' := rfl
      have h4 : Fm bz = F_C bc := by
        rw [← hbc]
        rfl
      rw [h3, h4]
      exact hFx
    exact ιC.isEmbedding.injective ((hmaxB (ιC x') h2 h1).trans hbc.symm)
  -- Fibre dimension inequality on the component.
  let sC : Csc ⟶ Spec (CommRingCat.of K) := F_C ≫ sT
  haveI : LocallyOfFiniteType sT := hlftT
  haveI : LocallyOfFiniteType Fm := by
    haveI : LocallyOfFiniteType g := hlftg
    haveI : AlgebraicGeometry.IsClosedImmersion i := hi
    show LocallyOfFiniteType (i ≫ g)
    infer_instance
  haveI : LocallyOfFiniteType F_C := by
    show LocallyOfFiniteType (ιC ≫ Fm)
    infer_instance
  haveI : LocallyOfFiniteType sC := by
    show LocallyOfFiniteType (F_C ≫ sT)
    infer_instance
  have hfib := Stacks.AlgebraicGeometry.topologicalKrullDim_le_fiber_add_imageClosure
    K sC sT F_C rfl bc
  rw [hdimC] at hfib
  have hdimIm : topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure
          (Set.range (fun x : Csc => F_C x)))).subscheme ≤
      ((Int.toNat k : ℕ) : WithBot ℕ∞) := by
    have h1 := Stacks.AlgebraicGeometry.FibreDimension.topologicalKrullDim_le_of_isInducing_of_range_subset
      (g := (Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure
          (Set.range (fun x : Csc => F_C x)))).subschemeι.base)
      (by
        exact (Scheme.IdealSheafData.vanishingIdeal
          (TopologicalSpace.Closeds.closure
            (Set.range (fun x : Csc => F_C x)))).subschemeι.isEmbedding.isInducing)
      (Set.subset_univ _)
    refine h1.trans_eq ?_
    rw [(Homeomorph.Set.univ T).isHomeomorph.topologicalKrullDim_eq, hTdim, hV]
    simp
  -- The fibre point `asFiber bc` is maximal in the fibre scheme.
  have hymax : ∀ w : F_C.fiber (F_C bc), w ⤳ F_C.asFiber bc → w = F_C.asFiber bc := by
    intro w hw
    have h1 : F_C.fiberι (F_C bc) w ⤳ bc := by
      have h2 : F_C.fiberι (F_C bc) w ⤳
          F_C.fiberι (F_C bc) (F_C.asFiber bc) :=
        hw.map (F_C.fiberι (F_C bc)).continuous
      rwa [Scheme.Hom.fiberι_asFiber] at h2
    have h2 : F_C (F_C.fiberι (F_C bc) w) = F_C bc := by
      rw [Stacks.AlgebraicGeometry.Scheme.Hom.apply_fiberι]
    have h3 := hmaxC (F_C.fiberι (F_C bc) w) h2 h1
    exact (F_C.fiberι (F_C bc)).isEmbedding.injective
      (h3.trans (Scheme.Hom.fiberι_asFiber F_C bc).symm)
  -- A maximal point's closure is an irreducible component.
  have hcomp_of_max : ∀ (S : Scheme.{u}) (y : S),
      (∀ w : S, w ⤳ y → w = y) →
      closure ({y} : Set S) ∈ irreducibleComponents S := by
    intro S y hy
    rw [← Stacks.AlgebraicGeometry.isMax_iff_closure_mem_irreducibleComponents y]
    intro b hb
    change b ⤳ y at hb
    exact le_of_eq (hy b hb)
  -- Local dimension of the fibre at `asFiber bc` is at most its height there:
  -- restrict to an affine neighbourhood, where components are finite.
  have hAt : Stacks.topologicalKrullDimAt (F_C.fiber (F_C bc)) (F_C.asFiber bc) ≤
      (@Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
        (F_C.asFiber bc) : WithBot ℕ∞) := by
    obtain ⟨idx, y₀, hy₀⟩ :=
      (F_C.fiber (F_C bc)).affineCover.exists_eq (F_C.asFiber bc)
    let V₀ : Scheme.{u} := (F_C.fiber (F_C bc)).affineCover.X idx
    let jV : V₀ ⟶ F_C.fiber (F_C bc) := (F_C.fiber (F_C bc)).affineCover.f idx
    have hjV : jV y₀ = F_C.asFiber bc := hy₀
    haveI : AlgebraicGeometry.IsOpenImmersion jV :=
      (F_C.fiber (F_C bc)).affineCover.map_prop idx
    haveI : IsLocallyNoetherian V₀ := by
      haveI : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFiniteType) :=
        AlgebraicGeometry.locallyOfFiniteType_isStableUnderBaseChange
      haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@LocallyOfFiniteType)
          (T.fromSpecResidueField (F_C bc)) :=
        ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
      haveI : LocallyOfFiniteType jV := by infer_instance
      haveI : LocallyOfFiniteType
          (CategoryTheory.Limits.pullback.snd F_C
            (T.fromSpecResidueField (F_C bc))) :=
        MorphismProperty.pullback_snd _ _ inferInstance
      haveI : LocallyOfFiniteType (jV ≫ F_C.fiberToSpecResidueField (F_C bc)) :=
        MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      exact LocallyOfFiniteType.isLocallyNoetherian
        (jV ≫ F_C.fiberToSpecResidueField (F_C bc))
    haveI : IsNoetherianRing Γ(V₀, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top V₀⟩
    haveI : TopologicalSpace.NoetherianSpace V₀ :=
      AlgebraicGeometry.noetherianSpace_of_isAffine
    have hymaxV : ∀ w : V₀, w ⤳ y₀ → w = y₀ := by
      intro w hw
      have h1 : jV w ⤳ F_C.asFiber bc := hjV ▸ hw.map jV.continuous
      exact jV.isOpenEmbedding.injective ((hymax (jV w) h1).trans hjV.symm)
    have hCmemV : closure ({y₀} : Set V₀) ∈ irreducibleComponents V₀ :=
      hcomp_of_max V₀ y₀ hymaxV
    let badV : Set (Set V₀) :=
      {C ∈ irreducibleComponents V₀ | C ≠ closure ({y₀} : Set V₀)}
    have hbad_fin : badV.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
        fun _ h => h.1
    let FsetV : Set V₀ := ⋃ C ∈ badV, C
    have hF_closed : IsClosed FsetV :=
      hbad_fin.isClosed_biUnion fun C hC =>
        isClosed_of_mem_irreducibleComponents C hC.1
    let U0V : Set V₀ := FsetVᶜ
    have hU0V_open : IsOpen U0V := hF_closed.isOpen_compl
    have hy₀U : y₀ ∈ U0V := by
      intro hmem
      obtain ⟨C, hCbad, hyC⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨hCmemC, hCne⟩ := hCbad
      have hsub : closure ({y₀} : Set V₀) ⊆ C :=
        closure_minimal (Set.singleton_subset_iff.mpr hyC)
          (isClosed_of_mem_irreducibleComponents C hCmemC)
      obtain ⟨x, hx⟩ := QuasiSober.sober hCmemC.1
        (isClosed_of_mem_irreducibleComponents C hCmemC)
      have hxy : x ⤳ y₀ := by
        rw [specializes_iff_mem_closure, hx]
        exact hsub (subset_closure (Set.mem_singleton y₀))
      have hx_eq : x = y₀ := hymaxV x hxy
      exact hCne (by rw [← hx, hx_eq])
    let U0Set : Set (F_C.fiber (F_C bc)) := jV '' U0V
    have hU0sub : U0Set ⊆
        closure ({F_C.asFiber bc} : Set (F_C.fiber (F_C bc))) := by
      rintro _ ⟨x₀, hx₀U, rfl⟩
      have hCw : irreducibleComponent x₀ ∈ irreducibleComponents V₀ :=
        irreducibleComponent_mem_irreducibleComponents x₀
      have hx₀Cw : x₀ ∈ irreducibleComponent x₀ := mem_irreducibleComponent
      have hCw_eq : irreducibleComponent x₀ = closure ({y₀} : Set V₀) := by
        by_contra hne
        exact hx₀U (Set.mem_biUnion ⟨hCw, hne⟩ hx₀Cw)
      have hy₀x₀ : y₀ ⤳ x₀ :=
        specializes_iff_mem_closure.mpr (hCw_eq ▸ hx₀Cw)
      rw [← specializes_iff_mem_closure, ← hjV]
      exact hy₀x₀.map jV.continuous
    have hU0_open : IsOpen U0Set := jV.isOpenEmbedding.isOpenMap U0V hU0V_open
    have hyU : F_C.asFiber bc ∈ U0Set := by
      show F_C.asFiber bc ∈ jV '' U0V
      exact ⟨y₀, hy₀U, hjV⟩
    refine ((Stacks.topologicalKrullDimAt_isLeast _ _).2 ⟨U0Set, hyU, hU0_open, rfl⟩).trans ?_
    rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton]
    exact Stacks.AlgebraicGeometry.FibreDimension.topologicalKrullDim_le_of_isInducing_of_range_subset
      Topology.IsInducing.subtypeVal (by simpa using hU0sub)
  -- Fibre height in the chart is at most fibre height in the stack.
  have hheight_le : @Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
        (F_C.asFiber bc) ≤
      @Order.height _ (specializationPreorder _)
        (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) := by
    have hΦmem : ∀ w : F_C.fiber (F_C bc),
        stackPointsMap liftZV
          (StackPoints.ofScheme q_Z (ιC (F_C.fiberι (F_C bc) w))) = v := by
      intro w
      have e1 : F_C (F_C.fiberι (F_C bc) w) = F_C bc :=
        Stacks.AlgebraicGeometry.Scheme.Hom.apply_fiberι F_C (F_C bc) w
      have e2 : F_C bc = g (i bz) := by
        show Fm (ιC bc) = g (i bz)
        exact congrArg Fm hbc
      rw [hcompat (ιC (F_C.fiberι (F_C bc) w))]
      show StackPoints.ofScheme t (F_C (F_C.fiberι (F_C bc) w)) = v
      rw [e1, e2, ← hcompat bz, hbz]
      exact hz
    let Φ : F_C.fiber (F_C bc) →
        {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v} :=
      fun w => ⟨StackPoints.ofScheme q_Z (ιC (F_C.fiberι (F_C bc) w)), hΦmem w⟩
    have hΦtop : Φ (F_C.asFiber bc) = ⟨z, hz⟩ := by
      apply Subtype.ext
      show StackPoints.ofScheme q_Z (ιC (F_C.fiberι (F_C bc) (F_C.asFiber bc))) = z
      rw [Scheme.Hom.fiberι_asFiber, hbc]
      exact hbz
    have hΦstrict : @StrictMono _ _ (specializationPreorder _)
        (specializationPreorder _) Φ := by
      intro w₁ w₂ hw
      change w₂ ⤳ w₁ ∧ ¬ w₁ ⤳ w₂ at hw
      change Φ w₂ ⤳ Φ w₁ ∧ ¬ Φ w₁ ⤳ Φ w₂
      have hamb : (Φ w₂).1 ⤳ (Φ w₁).1 :=
        ((hw.1.map (F_C.fiberι (F_C bc)).continuous).map ιC.continuous).map hcontq
      have hmono : Φ w₂ ⤳ Φ w₁ :=
        (Topology.IsInducing.subtypeVal
          (t := {ξ : StackPoints Z.W.toStack | stackPointsMap liftZV ξ = v})).specializes_iff.mp
          hamb
      refine ⟨hmono, fun hback => hw.2 ?_⟩
      have hEq : Φ w₁ = Φ w₂ := (hback.antisymm hmono).eq
      have hofEq : StackPoints.ofScheme q_Z (ιC (F_C.fiberι (F_C bc) w₁)) =
          StackPoints.ofScheme q_Z (ιC (F_C.fiberι (F_C bc) w₂)) :=
        congrArg Subtype.val hEq
      have hspB : ιC (F_C.fiberι (F_C bc) w₂) ⤳ ιC (F_C.fiberι (F_C bc) w₁) :=
        (hw.1.map (F_C.fiberι (F_C bc)).continuous).map ιC.continuous
      have hEqB : ιC (F_C.fiberι (F_C bc) w₂) = ιC (F_C.fiberι (F_C bc) w₁) :=
        etaleAtlas_eq_of_specializes_of_map_eq (Z.W.toStackOver X) hZprops
          q_Z hqZE _ _ hspB hofEq.symm
      have hEqF : F_C.fiberι (F_C bc) w₂ = F_C.fiberι (F_C bc) w₁ :=
        ιC.isEmbedding.injective hEqB
      have hEqw : w₂ = w₁ := (F_C.fiberι (F_C bc)).isEmbedding.injective hEqF
      subst hEqw
      exact specializes_rfl
    letI : Preorder {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v} :=
      specializationPreorder _
    apply Order.height_le
    intro p hp
    have hlast : (p.map Φ hΦstrict).last ≤
        (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) := by
      simp [hp, hΦtop]
    have hle := Order.length_le_height hlast
    simpa using hle
  -- Arithmetic in `WithBot ℕ∞`: `(k + n) ≤ height + k` gives `n ≤ height`.
  have hle1 : ((Int.toNat k + n : ℕ) : WithBot ℕ∞) ≤
      (@Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
        (F_C.asFiber bc) : WithBot ℕ∞) +
        ((Int.toNat k : ℕ) : WithBot ℕ∞) :=
    hfib.trans (add_le_add hAt hdimIm)
  have hle2 : (Int.toNat k : ℕ∞) + (n : ℕ∞) ≤
      @Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
        (F_C.asFiber bc) + (Int.toNat k : ℕ∞) := by
    rw [show ((Int.toNat k + n : ℕ) : WithBot ℕ∞) =
        ((Int.toNat k : ℕ∞) + (n : ℕ∞) : WithBot ℕ∞) by simp,
      show ((Int.toNat k : ℕ) : WithBot ℕ∞) =
        ((Int.toNat k : ℕ∞) : WithBot ℕ∞) by simp,
      show ((@Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
          (F_C.asFiber bc) : WithBot ℕ∞) +
          ((Int.toNat k : ℕ∞) : WithBot ℕ∞)) =
        ((@Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
          (F_C.asFiber bc) + (Int.toNat k : ℕ∞)) : WithBot ℕ∞) by simp] at hle1
    exact WithBot.coe_le_coe.mp hle1
  have hle3 : (n : ℕ∞) ≤
      @Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
        (F_C.asFiber bc) := by
    have hfin : (Int.toNat k : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
    have hle2' : (Int.toNat k : ℕ∞) + (n : ℕ∞) ≤
        (Int.toNat k : ℕ∞) +
          @Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
            (F_C.asFiber bc) := by
      rw [add_comm ((Int.toNat k : ℕ∞))
        (@Order.height _ (specializationPreorder (F_C.fiber (F_C bc)))
          (F_C.asFiber bc))]
      exact hle2
    exact (ENat.add_le_add_iff_left hfin).mp hle2'
  exact hle3.trans hheight_le

end HodgeAtoms.Stack

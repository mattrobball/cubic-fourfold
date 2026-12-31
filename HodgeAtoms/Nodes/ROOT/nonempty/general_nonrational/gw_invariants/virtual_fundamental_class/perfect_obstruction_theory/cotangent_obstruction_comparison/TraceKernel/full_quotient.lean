module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.thickening_pair

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- A flat family of algebraic spaces over a square-zero thickening induces
a square-zero quotient of rings on the full étale site of its reduction. -/
theorem squareZeroEtaleQuotient_fullSpace {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (p : X ⟶ AlgSpace.ofScheme.obj T) (p' : X' ⟶ AlgSpace.ofScheme.obj T')
    (hSquare : IsPullback j p p' (AlgSpace.ofScheme.map i))
    (hFlat : IsRepresentableWith (HoldsViaSome @Flat)
      (show StackInGroupoids.Hom (ofAlgSpace X') (ofAlgSpace (AlgSpace.ofScheme.obj T')) from
        HodgeAtoms.Stack.ofPresheafHom p'.hom)) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let K := etaleTopology S
    let φ := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap j)
      (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford X)
    Sheaf.IsLocallySurjective φ.structureMap ∧
      cotangentStructureKernelSquareZero φ.structureMap ∧
      ∀ U : AlgebraicSpaceEtaleObject S,
        ∀ x y : ((Sheaf.ringedInverseImage φ.geometric).obj
          (structureSheafCommRing (ofAlgSpace X').toSchPseudofunctor)).obj.obj (op U),
        φ.structureMap.hom.app (op U) x = 0 → φ.structureMap.hom.app (op U) y = 0 → x * y = 0 := by
  classical
  intro S K Φ
  obtain ⟨-, _, _, E, c, hc, hn, _, _, inv⟩ :=
    HodgeAtoms.thickeningEtaleInvariance i hi j p p' hSquare hFlat
  let S' := (ofAlgSpace X').toSchPseudofunctor
  let K' := etaleTopology S'
  let gs := algebraicSpaceStackMap j
  let hX := algebraicSpace_isDeligneMumford X
  let hY := algebraicSpace_isDeligneMumford X'
  let F := sectionPairFunctor gs hY hX
  let geom := inducedEtaleGeometricMorphism gs hY hX
  let O := structureSheafCommRing S
  let O' := structureSheafCommRing S'
  let φ : (Sheaf.ringedInverseImage geom).obj O' ⟶ O := Φ.structureMap
  let : HasBinaryProducts (AlgebraicSpaceEtaleObject S') :=
    etaleSite_hasBinaryProducts (ofAlgSpace X') hY
  let : HasPullbacks (AlgebraicSpaceEtaleObject S') :=
    etaleSite_hasPullbacks S'
  let : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    sectionPairFunctor_preservesBinaryProducts gs hY hX
  let : PreservesLimitsOfShape WalkingCospan F :=
    sectionPairFunctor_preservesPullbacks gs hY hX
  let : HasWeakSheafify K (Type (u + 1)) :=
    (instHasSheafifyType (J := K)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject S' =>
      terminal.from (F.obj V)) :=
    sectionPair_globalCoproductEpi gs hY hX
  have hsieve := sectionPairCoveringForFu gs hY hX
  let e := inverse_image_sheafified_representable K' K F hsieve
  have he := f_u_representable_eval K' K F hsieve
  suffices h : Sheaf.IsLocallySurjective φ ∧ ∀ U, ∀ x y :
      ((Sheaf.ringedInverseImage geom).obj O').obj.obj (op U),
      φ.hom.app (op U) x = 0 → φ.hom.app (op U) y = 0 → x * y = 0 by
    refine ⟨h.1, ?_, h.2⟩
    let ψ := (sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map (φ) ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} K).inv.app (ringCatSheaf (O))
    let m := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _) ψ
    intro V s t
    exact h.2 V ((kernel.ι m).val.app (op V) s) ((kernel.ι m).val.app (op V) t)
      (congrArg (fun a => a.val.app (op V) s) (kernel.condition m))
      (congrArg (fun a => a.val.app (op V) t) (kernel.condition m))
  apply ringedInverseImage_affineQuotient geom φ (affineEtale_coversByProperty S)
  intro U hU
  let W := E.inverse.obj U
  let d : E.functor.obj W ≅ U := E.counitIso.app U
  obtain ⟨-, -, -, aff, -, -, cart⟩ := inv U W d
  obtain ⟨A, -, ⟨a⟩⟩ := (isAffineEtaleObject_iff U).mp hU
  obtain ⟨B, hB, ⟨b⟩⟩ := (isAffineEtaleObject_iff W).mp (aff hU)
  obtain ⟨pt, hp, fac⟩ := thickeningSectionPair_universal j E c hc hn U W d
  let q := (e W).inv.hom.app (op U) pt
  refine ⟨W, q, ?_, ?_⟩
  · intro Y y
    obtain ⟨k,hk⟩ := fac Y ((e Y).hom.hom.app (op U) y)
    refine ⟨k, ?_⟩
    have inj : Function.Injective ((e Y).hom.hom.app (op U)) :=
      Function.LeftInverse.injective (g := (e Y).inv.hom.app (op U))
        (fun z => congrArg (fun m => m.hom.app (op U) z) (e Y).hom_inv_id)
    exact inj ((congrArg (fun m => m.hom.app (op U) pt) (he.1 k)).trans hk)
  · let l := d.inv.φ ≫ c W
    let k := AlgSpace.ofScheme.preimage (a.inv ≫ l ≫ b.hom)
    obtain ⟨hcart, -, hker, hsq, -⟩ := cart a.symm b.symm
    have hfo : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k :=
      ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hcart.flip hi.1,
        (congrArg (fun I => I ^ 2) hker).trans hsq⟩
    apply squareZero_affineChartSections (X := ofAlgSpace X) (Y := ofAlgSpace X') U W
      a b l k (AlgSpace.ofScheme.map_preimage _) hfo
    intro s
    let t := (toSheafify K' (structurePresheaf S')).app (op W) s
    let β := structureSheafRingMap gs hY hX
    have hβ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ φ =
        β := Equiv.apply_symm_apply _ _
    have heval := (cotangentPulledBackRingSections_exists geom φ q).choose_spec t
    refine heval.trans ?_
    have hβt : β.hom.app (op W) t = sectionwiseValue gs hY hX W s :=
      structureSheafRingMap_toSheafify_app gs hY hX W s
    rw [hβ, hβt]
    have h := he.2 ((sheafCompose K (forget CommRingCat.{u+1})).obj O) W
      (sectionwiseValue gs hY hX W s)
    refine (congrArg (fun m => m.hom.app (op U) pt) h).trans ?_
    refine (sectionwiseValue_hom_app_apply gs hY hX W s (op U) pt).trans ?_
    rw [hp]

end HodgeAtoms.Stack

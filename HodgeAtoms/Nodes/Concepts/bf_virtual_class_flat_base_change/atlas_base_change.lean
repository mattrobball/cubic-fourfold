module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency.types false in
/-- The scheme projection of an atlas to a fibre product is the given scheme map,
when the second projection composed with the atlas is isomorphic to its stack map. -/
@[blueprint "atlas_base_change_preimage_snd"]
theorem preimage_homOfStrongTrans_vcomp_snd {As U_V : Scheme.{u}}
    {Zstack Vstack : StackInGroupoids.{u}}
    (liftZV : StackInGroupoids.Hom Zstack Vstack)
    (p_V : StackInGroupoids.Hom (schemeStack U_V) Vstack)
    (qA : StackInGroupoids.Hom (schemeStack As) (twoFibreProductStack liftZV p_V))
    (ψ : As ⟶ U_V)
    (e : qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V ≅
      HodgeAtoms.schemeStackMap ψ) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj As) (Y := yoneda.obj U_V)
      (qA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V :
        (twoFibreProductStack liftZV p_V).toSchPseudofunctor.StrongTrans
          (schemeStack U_V).toSchPseudofunctor))) = ψ := by
  have hmap : homOfStrongTrans (X := yoneda.obj As) (Y := yoneda.obj U_V)
      (qA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V :
        (twoFibreProductStack liftZV p_V).toSchPseudofunctor.StrongTrans
          (schemeStack U_V).toSchPseudofunctor)) = yoneda.map ψ := by
    apply CategoryTheory.NatTrans.ext
    funext S
    ext x
    show (homOfStrongTrans (qA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V :
        (twoFibreProductStack liftZV p_V).toSchPseudofunctor.StrongTrans
          (schemeStack U_V).toSchPseudofunctor))).app S x = (yoneda.map ψ).app S x
    rw [homOfStrongTrans_app]
    have hdisc := CategoryTheory.Discrete.eq_of_hom
      ((e.hom.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
    exact hdisc
  calc yoneda.preimage (homOfStrongTrans (X := yoneda.obj As) (Y := yoneda.obj U_V)
        (qA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V :
          (twoFibreProductStack liftZV p_V).toSchPseudofunctor.StrongTrans
            (schemeStack U_V).toSchPseudofunctor)))
      = yoneda.preimage (yoneda.map ψ) := by rw [hmap]
    _ = ψ := yoneda.preimage_map ψ

/-- Identity composition with a scheme-stack map composite is the composite with
the presheaf form of the scheme map. -/
@[blueprint "atlas_base_change_id_vcomp"]
theorem id_vcomp_schemeStackMap_vcomp {S T : Scheme.{u}} {Vstack : StackInGroupoids.{u}}
    (α : S ⟶ T) (p : StackInGroupoids.Hom (schemeStack T) Vstack) :
    Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor))
        ((HodgeAtoms.schemeStackMap α).vcomp p) =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map α)).vcomp p := by
  rw [HodgeAtoms.schemeStackMap_def]
  set θ := ((Pseudofunctor.ofPresheafMap (yoneda.map α)).vcomp p) with hθ
  refine Eq.mpr (Pseudofunctor.StrongTrans.mk.injEq
      (Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor)) θ).app
      (Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor)) θ).naturality
      (Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor)) θ).naturality_naturality
      (Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor)) θ).naturality_id
      (Pseudofunctor.StrongTrans.vcomp (𝟙 ((schemeStack S).toSchPseudofunctor)) θ).naturality_comp
      θ.app θ.naturality θ.naturality_naturality θ.naturality_id θ.naturality_comp) ⟨?_, ?_⟩
  · funext S
    exact rfl
  · exact heq_of_eq (by
      funext a b f
      apply CategoryTheory.Iso.ext
      ext x
      refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app (𝟙 _) θ f x).trans ?_
      have h1 : (((𝟙 (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)) :
            Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S) ⟶
              Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S))).naturality
          f).hom.toNatTrans.app x = 𝟙 _ := Pseudofunctor.StrongTrans.id_naturality_hom_app f x
      rw [h1]
      first
      | (erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]; done)
      | (erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]; rfl)
      | exact (congrArg (· ≫ _) ((θ.app b).toFunctor.map_id _)).trans
          (CategoryTheory.Category.id_comp _)
      | (simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]; rfl))

/-- The identity of the stack of a scheme is representable by algebraic spaces, étale and
surjective. -/
@[blueprint "atlas_base_change_scheme_stack_id"]
theorem schemeStack_id_isRepresentableWith (W : Scheme.{u}) :
    IsRepresentableWith (HoldsViaSome @Etale) (𝟙 ((schemeStack W).toSchPseudofunctor)) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (𝟙 ((schemeStack W).toSchPseudofunctor)) := by
  constructor
  · refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack W))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro T
    refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
      simp
    rw [hid]
    exact inferInstanceAs (Etale (𝟙 T))
  · refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack W))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro T
    refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
      simp
    rw [hid]
    exact inferInstanceAs (AlgebraicGeometry.Surjective (𝟙 T))

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change of an étale surjective atlas `qA` of a two-fibre product of stacks
along a scheme map `αE : W ⟶ U_V` into the base chart: given `ψ : As ⟶ U_V` with `qA`
followed by the second projection 2-isomorphic to `schemeStackMap ψ`, this yields an
étale surjective representable map from the stack of the scheme fibre product
`Limits.pullback ψ αE` to the two-fibre product of stacks along `liftZV` and
`(schemeStackMap αE).vcomp p_V`. -/
@[blueprint "atlas_base_change_of_snd_iso"]
theorem atlas_baseChange_of_sndIso {As U_V : Scheme.{u}}
    {Zstack Vstack : StackInGroupoids.{u}}
    (liftZV : StackInGroupoids.Hom Zstack Vstack)
    (p_V : StackInGroupoids.Hom (schemeStack U_V) Vstack)
    (qA : StackInGroupoids.Hom (schemeStack As) (twoFibreProductStack liftZV p_V))
    (ψ : As ⟶ U_V)
    (hqAE : IsRepresentableWith (HoldsViaSome @Etale) qA)
    (hqAS : IsRepresentableWith (HoldsViaSome @Surjective) qA)
    (e0 : Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V ≅
      HodgeAtoms.schemeStackMap ψ))
    {W : Scheme.{u}} (αE : W ⟶ U_V) :
    ∃ pU : (schemeStack (Limits.pullback ψ αE)).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV
          ((HodgeAtoms.schemeStackMap αE).vcomp p_V)),
      IsRepresentableWith (HoldsViaSome @Etale) pU ∧
      IsRepresentableWith (HoldsViaSome @Surjective) pU := by
  obtain ⟨e⟩ := e0
  have hπψ := preimage_homOfStrongTrans_vcomp_snd liftZV p_V qA ψ e
  obtain ⟨hrepIdE, hrepIdS⟩ := schemeStack_id_isRepresentableWith W
  have hqUEq : Pseudofunctor.StrongTrans.vcomp
      (𝟙 ((schemeStack W).toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap αE).vcomp p_V) =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map αE)).vcomp p_V :=
    id_vcomp_schemeStackMap_vcomp αE p_V
  obtain ⟨pU0, hpU0E, hpU0S, -⟩ := pullback_atlas_base_change liftZV
    ((HodgeAtoms.schemeStackMap αE).vcomp p_V) p_V qA hqAE hqAS αE
    (𝟙 ((schemeStack W).toSchPseudofunctor)) hrepIdE hrepIdS hqUEq
  subst hπψ
  exact ⟨pU0, hpU0E, hpU0S⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Transport of an étale surjective atlas of a 2-fibre product along a 2-isomorphism of the
second leg, keeping the second projection. -/
@[blueprint "atlas_base_change_transport_iso"]
theorem atlas_transport_of_iso {Zstack Vstack : StackInGroupoids.{u}}
    (liftZV : StackInGroupoids.Hom Zstack Vstack) {W : Scheme.{u}}
    (m m' : (schemeStack W).toSchPseudofunctor ⟶ Vstack.toSchPseudofunctor)
    (θ : m ≅ m') {S : Scheme.{u}}
    (r : (schemeStack S).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV m)
    (hrE : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrS : IsRepresentableWith (HoldsViaSome @Surjective) r) :
    ∃ r' : (schemeStack S).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV m',
      IsRepresentableWith (HoldsViaSome @Etale) r' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r' ∧
      Nonempty (r' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV m' ≅
        r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV m) := by
  let κ : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor := 𝟙 _
  let e : m ≅ κ ≫ m' := θ ≪≫ (λ_ m').symm
  let lft := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} liftZV κ e
  have hκeq : ∀ U, (κ.app U).toFunctor.IsEquivalence := fun U => by
    first
    | (change Functor.IsEquivalence (𝟭 _); infer_instance)
    | (simp only [κ]; infer_instance)
  haveI : ∀ U, (κ.app U).toFunctor.IsEquivalence := hκeq
  have hlftEq : ∀ U, (lft.app U).toFunctor.IsEquivalence := fun U =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app liftZV κ e U
  have hfw : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack liftZV m) (Y := twoFibreProductStack liftZV m') lft :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun b => hlftEq ⟨op b⟩)
  have hlE := IsRepresentableWith.of_fiberwiseEquiv
    (X := twoFibreProductStack liftZV m) (Y := twoFibreProductStack liftZV m') lft hfw
    (HoldsViaSome @Etale) (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
      have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
      rw [hid]; exact inferInstanceAs (Etale (𝟙 S))⟩)
  have hlS := IsRepresentableWith.of_fiberwiseEquiv
    (X := twoFibreProductStack liftZV m) (Y := twoFibreProductStack liftZV m') lft hfw
    (HoldsViaSome @Surjective) (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
      have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
      rw [hid]; exact inferInstanceAs (AlgebraicGeometry.Surjective (𝟙 S))⟩)
  refine ⟨r ≫ lft, compositionRepresentableEtale r lft hrE hlE,
    compositionRepresentableSurjective r lft hrE hrS hlS, ⟨?_⟩⟩
  exact α_ r lft (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV m') ≪≫
    Bicategory.whiskerLeftIso r
      (TauCeti.Stack.twoFiberProduct.mapRightCompSnd.{u + 1, u} liftZV κ e ≪≫
      ρ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV m))

/-- A representable smooth scheme chart into a stack locally of finite type
over the base is itself locally of finite type over that base. Add the chart
as a summand of a smooth surjective atlas and restrict its structure map. -/
@[blueprint "atlas_base_change_chart_str_lft"]
theorem chartStr_locallyOfFiniteType {B : Scheme.{u}} (Z : StackOver B)
    (hZ : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Z) {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) Z.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) :
    LocallyOfFiniteType (Z.str ((a.app ⟨op U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := by
  obtain ⟨A₀, _⟩ := hZ.2
  let U' : Bool → Scheme.{u} := fun
    | false => A₀.U
    | true => U
  let a' : ∀ i : Bool, StackInGroupoids.Hom (schemeStack (U' i)) Z.X := fun
    | false => A₀.map
    | true => a
  have hSm : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (a' i) := by
    intro i
    cases i
    · exact A₀.isSmooth
    · exact ha
  have hRep : ∀ i, IsRepresentableWith
      (HoldsViaSome (fun {S T : Scheme.{u}} (_ : S ⟶ T) => True)) (a' i) := by
    intro i
    refine ⟨(hSm i).1, (hSm i).2.1, fun T t => ?_⟩
    obtain ⟨R, π, _⟩ := (hSm i).2.2 T t
    exact ⟨R, π, trivial⟩
  obtain ⟨f, hf⟩ := coproduct_glueStrongTrans_of_summands Z.X U' a'
  let A : SmoothAtlas Z.X.toSchPseudofunctor :=
    ⟨∐ U', f, coproduct_smoothRep_of_summands Z.X U' a' f hf hSm,
      coproduct_surjRep_of_summands Z.X U' a' f hf hRep (fun k _ _ x => by
        obtain ⟨v, hv⟩ := A₀.lift_geometricPoint k x
        exact ⟨false, v, hv⟩)⟩
  let i : U ⟶ A.U := Limits.Sigma.ι U' true
  haveI : LocallyOfFiniteType (Z.atlasStr A) :=
    (finite_type_atlas_criterion Z hZ.1).1.mpr hZ A
  haveI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Limits.Sigma.ι U' true))
  let z := ((A.map.app ⟨op A.U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  let v : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
  let w : (schemeStack A.U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨i⟩⟩
  have hincl : ((HodgeAtoms.schemeStackMap i).app ⟨op U⟩).toFunctor.obj v = w := by
    refine (schemeStackMap_app_obj_point i (b := op U) (𝟙 U)).trans ?_
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op U)).symm
      (Category.id_comp i)
  obtain ⟨e⟩ := hf true
  have hcompare := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op U⟩)).app v
  have hcompare' : Nonempty (((A.map.app ⟨op U⟩).toFunctor.obj w) ≅
      ((a.app ⟨op U⟩).toFunctor.obj v)) := by
    rw [← hincl]
    exact ⟨hcompare⟩
  have heq {T : Scheme.{u}} {s t : Z.X.toSchPseudofunctor.obj ⟨op T⟩} (e : s ≅ t) :
      Z.str s = Z.str t :=
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
      ((Z.toBase.app ⟨op T⟩).toFunctor.map e.hom)
  have hw : w = ((schemeStack A.U).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) :=
    congrArg (fun f : U ⟶ A.U => (show ULift.{u + 1} (Discrete (U ⟶ A.U)) from ⟨⟨f⟩⟩))
      (Category.comp_id i).symm
  obtain ⟨e'⟩ := hcompare'
  have hnat := (Cat.Hom.toNatIso (A.map.naturality i.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  have hz : Z.str ((Z.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z) =
      i ≫ Z.atlasStr A :=
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
      ((Cat.Hom.toNatIso (Z.toBase.naturality i.op.toLoc)).hom.app z)
  have h : Z.str ((a.app ⟨op U⟩).toFunctor.obj v) = i ≫ Z.atlasStr A := by
    rw [← heq e', hw]
    exact (heq hnat).trans hz
  change LocallyOfFiniteType (Z.str ((a.app ⟨op U⟩).toFunctor.obj v))
  rw [h]
  infer_instance

/-- Given a full substack `Z'` of a stack `Z` over `B` and a morphism `a : h_V ⟶ Z` whose
2-fibre product with the inclusion `Z' ⟶ Z` is represented by a scheme morphism `j : V' ⟶ V`,
there is a lifted morphism `a' : h_{V'} ⟶ Z'` which inherits `IsRepresentableWith Q` for every
base morphism property `Q`, and whose composite with the inclusion is the composite of `j`
with `a`. -/
@[blueprint "atlas_base_change_pullback_atlas_comp"]
theorem fullSubstack_pullback_atlas_with_comp {B : Scheme.{u}} {Z : StackOver B}
    (P : Z.X.toSchPseudofunctor.ObjectProperty) [hPiso : P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderMapObj] (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    {V V' : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack V) Z.X)
    (j : V' ⟶ V) (R : SpaceRep P.ι a) (e₀ : R.space ≅ yoneda.obj V')
    (he₀ : e₀.inv ≫ R.toBase = yoneda.map j) :
    let Z'_X : StackInGroupoids.{u} :=
      ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
    ∃ a' : StackInGroupoids.Hom (schemeStack V') Z'_X,
      a'.vcomp P.ι = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)).vcomp a ∧
      ∀ (Q : BaseHomProperty.{u}), IsRepresentableWith Q a → IsRepresentableWith Q a' := by
  let Z'_X : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
  let Z' : StackOver B :=
    ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
  let ι : Z'_X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := P.ι
  let e : yoneda.obj V' ≅ R.space := e₀.symm
  have he : e.hom ≫ R.toBase = yoneda.map j := he₀
  have hdisc_sub : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro Q b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have hcomp_nat_hom : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U₀ f b b' u x
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app f ι u.toLoc x).trans
      (Category.comp_id _)
  have hcomp_nat_inv : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ ι).naturality u.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U₀ f b b' u x
    have h2' : (f.naturality u.toLoc).hom.toNatTrans.app x ≫
        (f.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (f.naturality u.toLoc).hom_inv_id
    let e1 := (Cat.Hom.toNatIso ((f ≫ ι).naturality u.toLoc)).app x
    have hcomp : e1.hom ≫ (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((f ≫ ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e1.inv).symm.trans
      ((congrArg (e1.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e1.inv e1.hom _).symm.trans
          ((congrArg (· ≫ _) e1.inv_hom_id).trans (Category.id_comp _))))
  let jMap : (schemeStack V').toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  let jA : StackInGroupoids.Hom (schemeStack V') Z.X := jMap ≫ a
  have hpt_eq : ∀ {W₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W₀).toSchPseudofunctor.obj ⟨b⟩},
      pt (yoneda.obj W₀) x = pt (yoneda.obj W₀) y → x = y := by
    intro W₀ b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W₀)))) h
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack V').toSchPseudofunctor.obj T),
      P.prop T ((jA.app T).toFunctor.obj w) := by
    rintro ⟨b⟩ ⟨⟨f⟩⟩
    have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      hPiso.isClosedUnderIsomorphisms ⟨b⟩
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨e.hom.app b f⟩⟩)
    have hcsnd : c.snd = (jMap.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) := by
      apply hpt_eq
      change R.toBase.app b (e.hom.app b f) = f ≫ j
      have hhe := congrArg (fun η => η.app b f) he
      simpa using hhe
    have hiso : (ι.app ⟨b⟩).toFunctor.obj c.fst ≅
        (jA.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) :=
      c.iso ≪≫ (a.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
    exact (P.prop ⟨b⟩).prop_of_iso hiso c.fst.property
  let a' : (schemeStack V').toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor :=
    IntegralSubstack.fullSubstackLift P hStack jA hmem
  have hrep_transport : ∀ (Q : BaseHomProperty.{u}),
      IsRepresentableWith Q a → IsRepresentableWith Q a' := by
    intro Q hQ
    refine ⟨(schemeStack V').isGroupoid, Z'_X.isGroupoid, fun T t => ?_⟩
    obtain ⟨RA, hRA⟩ := hQ.2.2 T (t ≫ ι)
    let forward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          ⟨(jMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
        map := fun k =>
          ⟨(jMap.app ⟨b⟩).toFunctor.map k.fst, k.snd,
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
              ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
                (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    have hReq : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
    let E (b : Scheme.{u}ᵒᵖ) := (R.equiv b).asEquivalence
    let qObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        CategoricalPullback (ι.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst, d.iso.symm⟩
    let rObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
      (E b).inverse.obj (qObj b d)
    let uW (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (schemeStack V').toSchPseudofunctor.obj ⟨b⟩ :=
      ⟨⟨e.inv.app b (pt R.space (rObj b d))⟩⟩
    have hj_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor),
        (jMap.app ⟨b⟩).toFunctor.obj (uW b d) = d.fst := by
      intro b d
      apply hpt_eq
      change (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d))) = pt (yoneda.obj V) d.fst
      have hhe := congrArg (fun η => η.app b (e.inv.app b (pt R.space (rObj b d)))) he.symm
      have hinv : e.hom.app b (e.inv.app b (pt R.space (rObj b d))) = pt R.space (rObj b d) :=
        congrArg (fun η => η.app b (pt R.space (rObj b d))) e.inv_hom_id
      have hcounit : pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd = pt (yoneda.obj V) d.fst :=
        hom_eq (yoneda.obj V) ((E b).counitIso.app (qObj b d)).hom.snd
      have hmk : (⟨⟨pt R.space (rObj b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = rObj b d := by
        rcases rObj b d with ⟨⟨x⟩⟩
        rfl
      calc (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d)))
          = R.toBase.app b (e.hom.app b (e.inv.app b (pt R.space (rObj b d)))) := hhe
        _ = R.toBase.app b (pt R.space (rObj b d)) := congrArg (R.toBase.app b) hinv
        _ = pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd :=
            congrArg (fun z => pt (yoneda.obj V) ((R.equiv b).obj z).snd) hmk
        _ = pt (yoneda.obj V) d.fst := hcounit
    let backward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun d =>
          ⟨uW b d, d.snd, (hff b).preimageIso
            ((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso)⟩
        map := fun {d₁ d₂} k =>
          have hkw : (a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom =
              d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
          have hq : qObj b d₁ ⟶ qObj b d₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                show (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv =
                  d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst
                have h1 : d₁.iso.inv ≫ (d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv =
                    (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₂.iso.inv)
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) d₁.iso.inv_hom_id).trans (Category.id_comp _))))
                have h2 : d₁.iso.inv ≫ ((a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom) ≫ d₂.iso.inv =
                    d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst :=
                  congrArg (d₁.iso.inv ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) d₂.iso.hom_inv_id).trans (Category.comp_id _)))
                exact h1.symm.trans
                  ((congrArg (fun x => d₁.iso.inv ≫ x ≫ d₂.iso.inv) hkw.symm).trans h2) }
          have hr : pt R.space (rObj b d₁) = pt R.space (rObj b d₂) :=
            hom_eq R.space ((E b).inverse.map hq)
          have hu : uW b d₁ = uW b d₂ := by
            change (⟨⟨e.inv.app b (pt R.space (rObj b d₁))⟩⟩ :
              ULift.{u + 1} (Discrete (b.unop ⟶ V'))) = ⟨⟨e.inv.app b (pt R.space (rObj b d₂))⟩⟩
            rw [hr]
          { fst := eqToHom hu
            snd := k.snd
            w := (hff b).map_injective (by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
              rw [(hff b).map_preimage, (hff b).map_preimage]
              change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
                  ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₂)) ≫ d₂.iso.hom) =
                ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₁)) ≫ d₁.iso.hom) ≫
                  (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ d₂.iso.hom)
                  ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                    ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                      (CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _)))).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) hkw).trans (Category.assoc _ _ _).symm)))) }
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    let pbEquivW (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { functor := forward b
        inverse := backward b
        unitIso := NatIso.ofComponents (fun c => by
          have hcfst : c.fst = uW b ((forward b).obj c) := by
            rcases c with ⟨⟨⟨f⟩⟩, s, iso⟩
            let d := (forward b).obj ⟨⟨⟨f⟩⟩, s, iso⟩
            let z := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              ⟨⟨e.hom.app b f⟩⟩)
            have hzsnd : z.snd = d.fst := by
              apply hpt_eq
              change R.toBase.app b (e.hom.app b f) = f ≫ j
              have hhe := congrArg (fun η => η.app b f) he
              simpa using hhe
            let m : z ⟶ qObj b d :=
              { fst := (hff b).preimage
                  (z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                    (ι.app ⟨b⟩).toFunctor.map iso.hom)
                snd := eqToHom hzsnd
                w := by
                  show (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage _) ≫
                      ((ι.app ⟨b⟩).toFunctor.mapIso iso).inv =
                    z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
                  exact (congrArg (· ≫ _) ((hff b).map_preimage _)).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (z.iso.hom ≫ ·)
                        ((Category.assoc _ _ _).trans
                          ((congrArg (_ ≫ ·) ((ι.app ⟨b⟩).toFunctor.mapIso iso).hom_inv_id).trans
                            (Category.comp_id _))))) }
            let m' : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
                ⟨⟨e.hom.app b f⟩⟩) ⟶ (R.equiv b).obj (rObj b d) :=
              m ≫ ((E b).counitIso.app (qObj b d)).inv
            have hreq : e.hom.app b f = pt R.space (rObj b d) :=
              hom_eq R.space ((R.equiv b).preimage m')
            have hfeq : f = e.inv.app b (pt R.space (rObj b d)) := by
              rw [← hreq]
              exact (congrArg (fun η => η.app b f) e.hom_inv_id).symm
            exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V')))) hfeq
          refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
          apply (hff b).map_injective
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
                (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
                  ((forward b).obj c).iso).hom)) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom ≫
              (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          have hmp := (hff b).map_preimage
            (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
              ((forward b).obj c).iso).hom)
          rw [hmp, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b ((forward b).obj c))) ≫
                (ι.app ⟨b⟩).toFunctor.map c.iso.hom) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _)
              ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                  (CategoryTheory.Functor.map_id (a.app ⟨b⟩).toFunctor _)))).trans
              (Category.id_comp _))) (by
          intro c₁ c₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
        counitIso := NatIso.ofComponents (fun d =>
          CategoricalPullback.mkIso (eqToIso (hj_eq b d)) (Iso.refl _) (by
            change (a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d)) ≫ d.iso.hom =
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
                (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)) ≫
                ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 d.snd)
            have hmp := (hff b).map_preimage
              (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
              (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
              (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)
            rw [hmp, CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm)) (by
          intro d₁ d₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _) }
    have hForwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u ⋙ forward b' ≅
          forward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u := by
      intro b b' u
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso ((Cat.Hom.toNatIso (jMap.naturality u.toLoc)).app c.fst)
          (Iso.refl _) ?_) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
      change (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u).obj ((forward b).obj c)).iso.hom =
        (ι.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u).obj c).iso.hom) ≫
          ((t ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      have hlift : (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (jA.naturality u.toLoc).hom.toNatTrans.app c.fst :=
        (P.prop ⟨b'⟩).fullyFaithfulι.map_preimage
          (X := (((schemeStack V').toSchPseudofunctor.map u.toLoc ≫ a'.app ⟨b'⟩).toFunctor.obj c.fst))
          (Y := ((a'.app ⟨b⟩ ≫ Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst))
          ((jA.naturality u.toLoc).hom.toNatTrans.app c.fst)
      have h2 : (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((jMap.app ⟨b⟩).toFunctor.obj c.fst) :=
        hlift.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app jMap a u.toLoc c.fst)
      have h3 : (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          ((t ≫ ι).naturality u.toLoc).inv.toNatTrans.app c.snd :=
        (hcomp_nat_inv t u c.snd).symm
      rw [h2fp a (t ≫ ι) u ((forward b).obj c), h2fp a' t u c]
      have hrhs : (ι.app ⟨b'⟩).toFunctor.map
          ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (ι.app ⟨b'⟩).toFunctor.map
              ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) :=
        (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _))
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h2.symm).trans
          (congrArg (fun x =>
            (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (ι.app ⟨b'⟩).toFunctor.map
                ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫ x)
            h3.symm))).trans hrhs.symm
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u ⋙ backward b' ≅
          backward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u := fun u =>
      (CategoryTheory.Functor.leftUnitor _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (pbEquivW _).counitIso.symm _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (backward _)
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (hForwardNat u).symm (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u)
              (pbEquivW _).unitIso.symm ≪≫
            CategoryTheory.Functor.rightUnitor _)
    let SW : SpaceRep a' t :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙ backward b
        isEquivalence := fun b =>
          have := RA.isEquivalence b
          ((RA.equiv b).asEquivalence.trans (pbEquivW b).symm).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (RA.equiv _) (hBackwardNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hbase : SW.toBase = RA.toBase := by
      ext b x
      rfl
    exact ⟨SW, hbase.symm ▸ hRA⟩
  exact ⟨a', IntegralSubstack.fullSubstackLift_comp_ι P hStack jA hmem, hrep_transport⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Restrict a surjective étale atlas to a closed substack: there is a closed immersion
`j : U ⟶ V` from a scheme `U` admitting an étale surjective map `b` to the closed substack,
with `b` followed by the inclusion equal to `j` followed by the atlas. -/
@[blueprint "atlas_base_change_closed_atlas"]
theorem ClosedSubstack.exists_etale_atlas_of_atlas {B : Scheme.{u}} {Y : StackOver B}
    (Z : ClosedSubstack Y.X)
    {V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack V) Y.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ (U : Scheme.{u}) (j : U ⟶ V)
      (b : StackInGroupoids.Hom (schemeStack U) Z.toStack),
      AlgebraicGeometry.IsClosedImmersion j ∧
      (HodgeAtoms.schemeStackMap j).vcomp a = b.vcomp (Z.inclusionOver Y).left ∧
      IsRepresentableWith (HoldsViaSome @Etale) b ∧
      IsRepresentableWith (HoldsViaSome @Surjective) b := by
  letI : Z.objects.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
  letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  obtain ⟨R, hR⟩ := IsClosedImmersion.exists_spaceRep (X := Z.toStack) (Y := Y.X)
    (i := Z.objects.ι) Z.isClosedImmersion V a
  let U := hR.rep.pullback (𝟙 (yoneda.obj V))
  let j := hR.rep.snd (𝟙 (yoneda.obj V))
  have pb : IsPullback (hR.rep.fst (𝟙 (yoneda.obj V))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj V)) := hR.rep.isPullback (𝟙 (yoneda.obj V))
  let e : yoneda.obj U ≅ R.space :=
    pb.isoIsPullback R.space (yoneda.obj V) (IsPullback.id_horiz R.toBase)
  have he : e.hom ≫ R.toBase = yoneda.map j :=
    pb.isoIsPullback_hom_snd R.space (yoneda.obj V) (IsPullback.id_horiz R.toBase)
  obtain ⟨b, hbcomp, hb⟩ := fullSubstack_pullback_atlas_with_comp Z.objects Z.isStack a j R e.symm he
  exact ⟨U, j, b, hR.property_snd (𝟙 (yoneda.obj V)), hbcomp.symm, hb _ ha, hb _ hsur⟩

end HodgeAtoms.Stack
